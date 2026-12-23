module

public import QS.Proofs.TransverseAlgFiber
public import QS.Proofs.TransverseAlgBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Rescale by X on the remaining simultaneous poles. The two-coordinate estimate applies to D/X
even when p-X is small. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Equal

open QS.MixedArc QS.RankMixed.MixedArc Tilt

def drift (z : Jet F) (u : F) := z.D u / z.X

variable {z : Jet F} {v : QS.MixedArc.Place F} {J : F} {H : ℝ} {m : ℚ}

theorem drift_der (h : Flow z) : IsRealDeriv (drift z) where
  add x y := by simp only [drift,h.der.add,add_div]
  mul x y := by simp only [drift,h.der.mul,div_eq_mul_inv]; ring
  const c := by rw [drift,h.der.const,zero_div]

structure Thin (v : QS.MixedArc.Place F) (z : Jet F) (J : F) (H : ℝ) (m : ℚ) : Prop where
  state : Correct z
  moving : z.D z.K ≠ 0
  imag : J^2 = -1
  fixed : z.D (offset z) = 0
  norm : offset z = algebraMap ℝ F H
  hn : offset z ≠ 0
  pair : PairPlace v J z.K z.X
  dv : v.D = drift z
  free : z.p ∈ field z J
  pole : v.Exact z.p (-m)
  pos : 0 < m
  le : m ≤ 1

theorem thin (h : Correct z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (ho : z.D (offset z) = 0) (he : offset z = algebraMap ℝ F H) (hn : offset z ≠ 0)
    (q : PairPlace v J z.K z.X) (mp : z.p ∈ field z J)
    (p : v.Exact z.p (-m)) (pos : 0 < m) (le : m ≤ 1) :
    ∃ w, Thin w z J H m := by
  have di := (drift_der h.toFlow).deriv_eq_zero_of_sq_eq_neg_one hj
  have inc : IntermediateField.adjoin ℝ ({J} : Set F) ≤ unitBase J z.K :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  let w := constantsPlace (drift_der h.toFlow) di v.ord v.ho (fun _ ha => q.unit _ (inc ha))
  exact ⟨w,h,hk,hj,ho,he,hn,⟨di,q.hG,q.hz,q.unit,q.pole.ne,q.pole.ord_eq⟩,
    rfl,mp,⟨p.ne,p.ord_eq⟩,pos,le⟩

namespace Thin

variable (h : Thin v z J H m)
include h

theorem unit {a : F} (ha : a ∈ unitBase J z.K) (n : a ≠ 0) : v.Exact a 0 :=
  ⟨n,h.pair.unit _ ha n⟩

theorem base {a : F} (ha : a ∈ unitBase J z.K) : v.Bound a 0 := by
  by_cases n : a = 0
  · exact Or.inl n
  exact (h.unit ha n).bound

theorem k : v.Exact z.K 0 := h.unit memK (left_ne_zero_of_mul_eq_one h.state.unit)

theorem r : v.Exact z.r 0 :=
  h.unit (memr h.state.toFlow) (right_ne_zero_of_mul_eq_one h.state.unit)

theorem g : v.Exact z.G 0 := h.unit (memG h.norm) h.state.spin

theorem temp : v.Bound z.T (-m) := by
  have b := ((h.g.bound.mono (by linarith [h.pos] : -2*m ≤ 0)).sub
    ((h.pole.bound.pow 2).mono (by push_cast; linarith)))
  rw [Jet.G,add_sub_cancel_left] at b
  rcases v.cases_bound z.T (-m) with t|⟨n,t,l⟩
  · exact t
  have e := (t.pow 2).le b
  push_cast at e
  linarith

theorem dx : v.Small (z.D z.X/z.X^2 - 1) 0 := by
  have l := h.le
  rw [h.state.dX,show (z.X^2+2*z.r*z.T-z.r^2)/z.X^2-1 = (2*z.r*z.T-z.r^2)/z.X^2
    by field_simp [h.pair.pole.ne]; ring]
  have a := ((v.num 2).mul h.r).bound.mul h.temp
  have b : v.Bound (2*z.r*z.T-z.r^2) (-1) :=
    (a.mono (by linarith)).sub ((h.r.bound.pow 2).mono (by norm_num))
  exact (b.div (h.pair.pole.pow 2)).small (by norm_num)

theorem rate : ∀ {a : F} {n : ℚ}, a ∈ field z J → v.Bound a n → v.Bound (v.D a) n := by
  have u := ((h.pole.bound.mono (by linarith [h.le] : -1 ≤ -m)).sub h.pair.pole.bound)
  have k : v.Bound (v.D z.K) 0 := by
    rw [h.dv,drift,h.state.dK]
    exact ((((v.num 2).mul h.k).bound.mul u).div h.pair.pole).mono (by linarith)
  have x : v.Bound (z.D z.X/z.X^2) 0 := by
    simpa only [sub_add_cancel] using h.dx.bound.add v.one.bound
  have e : v.D z.X = z.D z.X / z.X^2 * z.X := by
    rw [h.dv,drift]
    field_simp [h.pair.pole.ne]
  intro a n ma ha
  simpa only [add_zero] using h.pair.rate (in_closure.mp ma) e k x ha

theorem closed : ∀ u ∈ field z J, v.D u ∈ field z J := by
  intro a ha
  have n : z.p-z.X ≠ 0 := fun e => h.moving (by rw [h.state.dK,e,mul_zero])
  have m := field_closed h.state.toFlow h.moving h.imag h.free (memT h.norm h.free) a ha
  have q := mul_mem m (sub_mem h.free (memX (z := z) (J := J)))
  rw [Jet.euler,div_mul_cancel₀ _ n] at q
  rw [h.dv,drift]
  exact div_mem q memX

def germ (s : Thin v z J H m) : QS.MixedArc.Germ F :=
  ⟨v,field z J,v.D,v.hd,s.closed,s.rate⟩

theorem memD {a : F} (ma : a ∈ field z J) : z.D a ∈ field z J := by
  have t := mul_mem (h.closed a ma) (memX (z := z) (J := J))
  rwa [h.dv,drift,div_mul_cancel₀ _ h.pair.pole.ne] at t

theorem d_bound {a : F} {n : ℚ} (ma : a ∈ field z J) (ha : v.Bound a n) :
    v.Bound (z.D a) (n-1) := by
  have t := (h.rate ma ha).mul h.pair.pole.bound
  rwa [h.dv,drift,div_mul_cancel₀ _ h.pair.pole.ne,← sub_eq_add_neg] at t

end Thin

end Equal

end

end QS.RankTransverse.V
