module

public import QS.Lib.IndependentClockSupportApplication
import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The four free faces in the actual chart. Remove the common power of
the signed clock rate, with the same phase convention as Station. This
identity holds for the entire series, before imposing any window. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (World)
open Station Cert PressurePlace PressurePlace.Face

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M]
  {a : p.Pair M} {c : Chart a}

def rate (a : p.Pair M) := incl a (orientation f.r) * incl a u.N

theorem rate_ne (a : p.Pair M) : rate a ≠ 0 :=
  mul_ne_zero ((map_ne_zero_iff _ (incl a).injective).mpr (Site.j_ne _))
    ((map_ne_zero_iff _ (incl a).injective).mpr u.N_ne)

theorem sign_sq (a : p.Pair M) : incl a (orientation f.r)^2 = -1 := by
  rw [← map_pow,Site.j_sq,map_neg,map_one]

/-- Slots 2 through 9 are exactly the profiles in Station's environment. -/
def params (a : p.Pair M) : ℕ → M
  | 2 => Support.shift a
  | 3 => incl a (orientation f.r * u.B₁₁)
  | 4 => incl a u.d₀
  | 5 => cubicProfile a
  | 6 => incl a (u.N * u.d.profiles.I₂)
  | 7 => incl a (u.d.profiles.b 2 0)
  | 8 => incl a u.C₁₂
  | _ => incl a (orientation f.r * u.C₂₁)

def fixed (a : p.Pair M) (j : ℕ) := (Station.model j).val (params a)

def coord (c : Chart a) (j : ℕ) :=
  if 4 ≤ j ∧ j ≤ 15 then c.y j else Support.scalar (fixed a j)

private theorem at_profile {i : ℕ} {z : ℂ} (hi : 25 ≤ i)
    (hz : u.jets i = ClockExclusion.c z)
    (he : incl a z = (rate a ^ weight i * incl a (orientation f.r) ^ phase i) * fixed a i) :
    Harmonic.inputs c.y i =
      Support.scalar (rate a ^ weight i * incl a (orientation f.r) ^ phase i) * coord c i := by
  rw [coord,ite_eq_right (by omega),← map_mul,← he,← profile c hi hz]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_comm]
  rfl

-- The twenty used slots have different clock powers and profile substitutions.
set_option maxHeartbeats 800000 in
theorem normalized (c : Chart a) (i : ℕ) (hi : used i) :
    Harmonic.inputs c.y i =
      Support.scalar (rate a ^ weight i * incl a (orientation f.r) ^ phase i) * coord c i := by
  have hj := sign_sq a
  have hn := (map_ne_zero_iff _ (incl a).injective).mpr u.N_ne
  have hk : (rate a)⁻¹ * incl a (orientation f.r) = (incl a u.N)⁻¹ := by
    apply mul_left_cancel₀ (rate_ne a)
    rw [← mul_assoc,mul_inv_cancel₀ (rate_ne a),one_mul,rate,mul_assoc,mul_inv_cancel₀ hn,mul_one]
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
      i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨
      i = 29 ∨ i = 30 ∨ i = 35 ∨ i = 37 by unfold used at hi;omega) with
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · norm_num [Harmonic.inputs,Harmonic.model,coord,fixed,Station.model,weight,phase,Formula.val]
  · norm_num [Harmonic.inputs,Harmonic.model,coord,fixed,Station.model,weight,phase,Formula.val]
  · have he : rate a * incl a (orientation f.r) = -(incl a u.N) := by
      rw [rate,mul_right_comm,← sq,hj,neg_one_mul]
    change c.y 2 = Support.scalar (rate a ^ (1:ℤ) * incl a (orientation f.r) ^ 1) *
      Support.scalar ((-1:ℤ) : M)
    rw [y2,zpow_one,pow_one,he]
    simp
    ring
  · change c.y 3 = Support.scalar (rate a ^ (-1:ℤ) * incl a (orientation f.r) ^ 1) *
      Support.scalar ((1:ℤ) : M)
    rw [y3,zpow_neg_one,pow_one,hk,map_inv₀]
    simp
  iterate 8
    · norm_num [Harmonic.inputs,Harmonic.model,Harmonic.rate,Harmonic.j,Harmonic.n,
        coord,weight,phase,Formula.val,Edge.prod,val_power,y0,y2,rate]
  · refine at_profile (c := c) (i := 25) (z := u.d.profiles.b 2 0) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params]
  · refine at_profile (c := c) (i := 26) (z := u.B₁₁) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params,Station.B]
    rw [← mul_assoc,← sq,hj];ring
  · refine at_profile (c := c) (i := 27) (z := u.d.profiles.b 0 2) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params,Station.B,Station.e,Edge.sum,
      Support.shift,paired,Site.offset]
  · refine at_profile (c := c) (i := 28) (z := u.C₃₀) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params,q₀,Edge.sum,cubicProfile]
  · refine at_profile (c := c) (i := 29) (z := u.C₂₁) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params]
    rw [← mul_assoc,← sq,hj];ring
  · refine at_profile (c := c) (i := 30) (z := u.C₁₂) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params]
  · refine at_profile (c := c) (i := 35) (z := u.d.profiles.I₂) (by decide)
      (ActiveClock.taylor_const _ _) ?_
    norm_num [weight,phase,fixed,Station.model,Formula.val,params,Station.W,hk]
    rw [← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  refine at_profile (c := c) (i := 37) (z := u.d.profiles.pp) (by decide)
      (ActiveClock.taylor_const _ _) ?_
  norm_num [weight,phase,fixed,Station.model,Formula.val,params,Station.B,Station.e,Station.d,
    Edge.sum,Support.shift,paired,Site.offset,Site.d₀,map_ofNat]
  ring

theorem bounded_mono {R : Type*} [CommMonoid R] (x : ℕ → R) {m : ℕ} (hm : m < 256^39) :
    mono x m = ∏ j ∈ Finset.range 39, x j ^ digit m j := by
  rw [mono_eq_prod _ (le_max_left m 39)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 39))
  intro i _ hi
  have ht : m < 256 ^ i := hm.trans_le (Nat.pow_le_pow_right (by decide) (by
    simp only [Finset.mem_range] at hi; omega))
  rw [digit,Nat.div_eq_of_lt ht,Nat.zero_mod,pow_zero]

private theorem slots_prod (c : Chart a) (m l : ℕ)
    (hu : ∀ i < l, digit m i = 0 ∨ used i) :
    (∏ i ∈ Finset.range l, Harmonic.inputs c.y i ^ digit m i) =
      Support.scalar (rate a ^ degN weight m l * incl a (orientation f.r) ^ angle m l) *
        (∏ i ∈ Finset.range l, coord c i ^ digit m i) := by
  induction l with
  | zero => simp [degN,angle]
  | succ l ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,ih (fun i hi => hu i (by omega)),
      degN,angle]
    rcases hu l (by omega) with he|he
    · simp [he]
    rw [normalized c l he,zpow_add₀ (rate_ne a),zpow_mul,zpow_natCast,pow_add,pow_mul]
    simp only [map_mul,map_pow,mul_pow]
    ring

private theorem term (c : Chart a) {w : ℤ} {m : ℕ} (h : valid w m = true) :
    mono (Harmonic.inputs c.y) m =
      Support.scalar (rate a ^ w) * (-1)^(angle m 39/2) * mono (coord c) m := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at h
  rw [bounded_mono _ h.1.1,bounded_mono _ h.1.1,slots_prod c m 39 h.2,h.1.2.1]
  have he : incl a (orientation f.r)^angle m 39 = (-1)^(angle m 39/2) := by
    conv_lhs => rw [h.1.2.2,pow_mul,sign_sq]
  rw [he,map_mul,map_pow,map_neg,map_one]

theorem face (c : Chart a) {w : ℤ} {q : CPoly} {F : Formula} (h : Station.ok w q F = true) :
    eval (Harmonic.inputs c.y) q =
      Support.scalar (rate a ^ w) * eval (coord c) (Station.change q) := by
  have hv := (Bool.and_eq_true _ _).mp h |>.1
  clear h
  induction q with
  | nil => simp [eval_nil,Station.change]
  | cons v q ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [eval_cons,term c hv.1,Station.change,List.map_cons,eval_cons,ih hv.2]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Station.change]
    ring

end
end QS.ClockExclusion.Column
