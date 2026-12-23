module

public import QS.Lib.ClockUnitPlaceJets
public import QS.Lib.ClockZeroPlaceCode
public import QS.Lib.ClockPhaseLimits
import QS.Lib.CertSum
import QS.Lib.MomentFieldPowerCore
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Reading a face at an ordinary zero

Write each normalizing factor as k^a t^b r^c. We check the gap between
the row weight and each monomial on the extremal rays of a cone. The
actual order lies in its interior, so only the zero gaps contribute.
A scale with exponent zero throughout needs no condition on its order.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open UnitPlace PressurePlace.Face Cert

noncomputable section

structure Scales where
  k : Ser
  t : Ser
  r : Ser
  nk : k ≠ 0
  nt : t ≠ 0
  nr : r ≠ 0

def Scales.atW (l : Scales) (a : Vec) : Ser := l.k^a.1 * l.t^a.2.1 * l.r^a.2.2

def Scales.order (l : Scales) (v : Place) (a : Vec) : ℚ :=
  a.1 * v.o l.k + a.2.1 * v.o l.t + a.2.2 * v.o l.r

def Inside (l : Scales) (v : Place) (rs : List Vec) : Prop :=
  ∀ a : Vec, (∀ b ∈ rs, 0 ≤ dot a b) → a ≠ 0 → 0 < l.order v a

variable {l : Scales} {v : Place} {rs : List Vec} {a b : Vec}

theorem Scales.nonzero (l : Scales) (a : Vec) : l.atW a ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ l.nk) (zpow_ne_zero _ l.nt))
    (zpow_ne_zero _ l.nr)

theorem Scales.ord (l : Scales) (v : Place) (a : Vec) : v.o (l.atW a) = l.order v a := by
  rw [atW, v.law.mul _ _ (mul_ne_zero (zpow_ne_zero _ l.nk) (zpow_ne_zero _ l.nt))
    (zpow_ne_zero _ l.nr),v.law.mul _ _ (zpow_ne_zero _ l.nk) (zpow_ne_zero _ l.nt),
    v.law.zpow l.nk,v.law.zpow l.nt,v.law.zpow l.nr,order]

theorem Scales.plus (l : Scales) (a b : Vec) : l.atW (a+b) = l.atW a * l.atW b := by
  simp only [atW,Prod.fst_add,Prod.snd_add,zpow_add₀ l.nk,zpow_add₀ l.nt,zpow_add₀ l.nr]
  ring

theorem Scales.z (l : Scales) : l.atW 0 = 1 := by simp [atW]

theorem Scales.nsmul (l : Scales) (a : Vec) (m : ℕ) :
    l.atW (m • a) = (l.atW a)^m := by
  induction m with
  | zero => rw [zero_smul,l.z,pow_zero]
  | succ m ih => rw [succ_nsmul,l.plus,ih,pow_succ]

def Slots (l : Scales) (v : Place) (W : ℕ → Vec) (z : ℕ → Ser) (y : ℕ → ℂ) : Prop :=
  ∀ i, At v (z i * l.atW (if i < 19 then W i else 0)) (y i)

theorem Scales.mono (l : Scales) (W : ℕ → Vec) (z : ℕ → Ser) (m : ℕ) :
    Cert.mono (fun i => z i * l.atW (if i < 19 then W i else 0)) m =
      l.atW (total W m) * Cert.mono z m := by
  let f (i : ℕ) := (W i).1
  let g (i : ℕ) := (W i).2.1
  let h (i : ℕ) := (W i).2.2
  have he : (fun i => z i * l.atW (if i < 19 then W i else 0)) =
      (fun i => l.k ^ cap f i * (l.t ^ cap g i * (l.r ^ cap h i * z i))) := by
    funext i
    by_cases hi : i < 19
    · simp only [hi,ite_true,atW,cap,f,g,h]; ring
    simp [hi,l.z,cap]
  rw [he,PhaseTest.weighted_mono l.nk,PhaseTest.weighted_mono l.nt,
    PhaseTest.weighted_mono l.nr]
  simp only [atW,total,f,g,h,mul_assoc]

variable {W : ℕ → Vec} {z : ℕ → Ser} {y : ℕ → ℂ} {p : CPoly}

theorem Slots.term (h : Slots l v W z y) (hi : Inside l v rs) (m : ℕ)
    (hb : ∀ b ∈ rs, 0 ≤ dot (a-total W m) b) :
    At v (l.atW a * mono z m) (if total W m = a then mono y m else 0) := by
  have he (n : ℕ) : At v (∏ i ∈ Finset.range n,
      (z i * l.atW (if i < 19 then W i else 0)) ^ digit m i)
      (∏ i ∈ Finset.range n, y i ^ digit m i) := by
    induction n with
    | zero => simpa using At.one v
    | succ n ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      exact ih.mul (At.pow (h n) _)
  have hh : At v (mono (fun i => z i * l.atW (if i < 19 then W i else 0)) m)
      (mono y m) := he m
  rw [l.mono] at hh
  split
  · rename_i ht
    rwa [ht] at hh
  rename_i ht
  have hs : v.small (l.atW (a-total W m)) := Or.inr
    (by rw [l.ord]; exact hi _ hb (sub_ne_zero.mpr (Ne.symm ht)))
  rw [At.zero]
  simpa only [← mul_assoc,← l.plus,sub_add_cancel] using hs.mul hh.reg

theorem Slots.limit (h : Slots l v W z y) (hi : Inside l v rs)
    (hb : bound W rs a p = true) :
    At v (l.atW a * eval z p) (eval y (face W a p)) := by
  induction p with
  | nil => simp only [face,List.filter_nil,eval_nil,mul_zero,At.zero]; exact Or.inl rfl
  | cons e p ih =>
    obtain ⟨he,hb⟩ := Bool.and_eq_true_iff.mp hb
    have hc : At v (e.1 : Ser) (e.1 : ℂ) := by simpa only [map_intCast] using At.fixed v e.1
    have hh := (hc.mul (h.term hi e.2 (a := a) (by simpa only [List.all_eq_true,
      decide_eq_true_eq] using he))).add (ih hb)
    rw [eval_cons, mul_add, mul_left_comm (l.atW a)]
    simp only [face,List.filter_cons,decide_eq_true_eq] at hh ⊢
    split_ifs at hh ⊢ <;> simpa only [eval_cons,mul_zero,zero_add] using hh

theorem Slots.vanish (h : Slots l v W z y) (hi : Inside l v rs)
    (hb : bound W rs a p = true) (hz : eval z p = 0) :
    eval y (face W a p) = 0 := by
  have he := h.limit hi hb
  rw [hz,mul_zero] at he
  exact he.eq (At.zero.mpr (Or.inl rfl))

end

end QS.ClockCurve.Curve.ZeroPlace
