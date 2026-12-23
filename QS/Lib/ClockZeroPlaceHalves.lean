module

public import QS.Lib.ClockZeroPlaceSigned
public import QS.Lib.ClockZeroPlaceSmallAlgebra
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Bilinear leading test

The simultaneous signed variables R = (p+jY)/2 and S = (p-jY)/2
give G = 4RS. The indicial equations preclude a pole of G/K as
long as neither signed variable is O(K).
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace PressurePlace.Face Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} {j : ℂ} {y : ℕ → ℂ}

structure Quiet (u : Curve) (v : Place) (j : ℂ) : Prop where
  sign : j^2 = -1
  tilt : At v (u.x*u.K) (j*u.n)
  p : v.small (u.p*u.K)
  y : v.small (u.Y*u.K)

theorem Root.quiet {x : ℂ} (h : Root u v j x 0) (hx : x = j ∨ x = 2*(j*0)-j) :
    Quiet u v x := by
  refine ⟨?_,h.tilt,At.zero.mp (by simpa using h.rate),At.zero.mp (by simpa using h.spin)⟩
  rcases hx with rfl|rfl <;> simpa using h.sign

namespace Quiet

theorem speed (h : Quiet u v j) (w : Local u v) (ho : w.θ ≤ v.o u.K) :
    v.o u.K = w.θ ∧ At v (u.K/w.t) (2*(j*u.n)) := by
  have hn := mul_ne_zero (sign_ne h.sign) u.nn
  have hp : At v (u.P*u.K) (-(j*u.n)) := by
    simpa only [u.pn,add_mul,add_sub_cancel_right,zero_sub] using (At.zero.mpr h.p).sub h.tilt
  simpa only [neg_mul_neg] using w.exact_speed ho hp (neg_ne_zero.mpr hn)

theorem small_q (h : Quiet u v j) (a : ℂ) : v.small (PhaseTest.q u a*u.K) := by
  rw [PhaseTest.q,sub_mul,mul_assoc,mul_comm (c a)]
  exact h.p.sub (h.y.mul (v.const _))

end Quiet

namespace Pair

def S (u : Curve) (j : ℂ) := c (1/2)*PhaseTest.q u j
def R (u : Curve) (j : ℂ) := u.p - S u j

theorem identities (u : Curve) (j : ℂ) :
    PhaseTest.q u j = 2*S u j ∧ PhaseTest.q u (-j) = 2*R u j := by
  simp only [PhaseTest.q,R,S,map_neg,map_div₀,map_one,map_ofNat]
  have h2 := two_ne
  constructor <;> field_simp
  ring

def data (u : Curve) (j : ℂ) (i : ℕ) :=
  if i < 5 then PhaseTest.data u j i else
  if i < 12 then (derivative ℂ)^[i-5] (R u j) else
  if i < 19 then (derivative ℂ)^[i-12] (S u j) else PhaseTest.data u j i

theorem frame (h : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j)) :
    Frame u v (data u j) y u.x (R u j) (S u j) := by
  have he : S u j ∈ u.E := mul_mem (memC u _) h.eq
  refine ⟨h.k,h.ki,?_,h.tilt,sub_mem h.ep he,he,?_,?_⟩
  · rintro i (rfl|rfl|hi)
    · exact h.fixed _ (Or.inl rfl)
    · exact h.fixed _ (Or.inr (Or.inl rfl))
    rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)]
    exact h.fixed _ (by omega)
  · intro i hi
    rw [data,ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left]
  intro i hi
  rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem jets (u : Curve) (j : ℂ) (i : ℕ) :
    (derivative ℂ)^[i] (R u j) + (derivative ℂ)^[i] (S u j) = (derivative ℂ)^[i] u.p ∧
    2*(derivative ℂ)^[i] (S u j) = (derivative ℂ)^[i] (PhaseTest.q u j) := by
  induction i with
  | zero => exact ⟨sub_add_cancel _ _,(identities u j).1.symm⟩
  | succ i ih =>
    simp only [Function.iterate_succ_apply',← ih.1,← ih.2,map_add,
      show ∀ a : Ser, derivative ℂ (2*a) = 2*derivative ℂ a by
        intro a; rw [two_mul,map_add,two_mul],and_self]

theorem val (u : Curve) (j : ℂ) (i : ℕ) :
    (Small.halves i).val (data u j) = PhaseTest.data u j i := by
  by_cases h : i < 5
  · simp [Small.halves,h,Formula.val,data]
  by_cases h' : i < 12
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    simp only [Small.halves,ite_eq_right h,ite_eq_left h',Formula.val]
    rw [show 5+a+7 = 12+a by omega]
    have h₁ : data u j (5+a) = (derivative ℂ)^[a] (R u j) := by
      rw [data,ite_eq_right h,ite_eq_left h',Nat.add_sub_cancel_left]
    have h₂ : data u j (12+a) = (derivative ℂ)^[a] (S u j) := by
      rw [data,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    rw [h₁,h₂,(jets u j a).1,PhaseTest.data,ite_eq_left h',jet_p _ _ _ (by omega),
      ← Tilt.taylor_iter]
    rfl
  by_cases hh : i < 19
  · simp only [Small.halves,ite_eq_right h,ite_eq_right h',ite_eq_left hh,Formula.val,
      num,Int.cast_ofNat,data,PhaseTest.data]
    exact (jets u j _).2
  simp [Small.halves,h,h',hh,Formula.val,data]

theorem half_row {p : CPoly} (hh : Small.halfOk p = true) (hj : j^2 = -1)
    (hz : eval (PhaseTest.data u j) p = 0) : eval (data u j) (Small.halved p) = 0 := by
  obtain ⟨hb,hs⟩ := Bool.and_eq_true_iff.mp hh
  have hk : data u j 0 * data u j 1 = 1 := by
    change u.k * jetVars u.d u.s 1 = _
    rw [jet_k_inv u.hr u.hs]
    exact mul_inv_cancel₀ u.nk
  have hn : data u j 2 * data u j 3 = 1 := by
    change jetVars u.d u.s 2 * jetVars u.d u.s 3 = _
    rw [jet_n,jet_n_inv]
    exact mul_inv_cancel₀ u.cn
  have hj' : data u j 19 ^ 2 = -1 := by
    change c j ^ 2 = _
    rw [← map_pow,hj,map_neg,map_one]
  rw [Small.halved,reduce_ser _ hk hn hj',Formula.eval_poly _ hs,val_substitute _ _ hb,
    funext (val u j),hz]

theorem impossible (h : Quiet u v j) (w : Local u v) (ho : w.θ ≤ v.o u.K) (ch : Small.Checks)
    (ha : R u j ≠ 0) (hb : S u j ≠ 0)
    (la : -2*v.o u.k < v.o (R u j)⁻¹) (ua : v.o (R u j)⁻¹ < 2*v.o u.k)
    (lb : -2*v.o u.k < v.o (S u j)⁻¹) (ub : v.o (S u j)⁻¹ < 2*v.o u.k)
    (hs : -2*v.o u.k < v.o (R u j)⁻¹+v.o (S u j)⁻¹) : False := by
  let m := v.o (R u j)⁻¹/v.o u.k
  let z := v.o (S u j)⁻¹/v.o u.k
  have hm : m < 2 := (div_lt_iff₀ w.hk).mpr ua
  have hsum : -2 < m+z := by
    unfold m z
    rw [← add_div]
    exact (lt_div_iff₀ w.hk).mpr hs
  have na := inv_ne_zero ha
  have nb := inv_ne_zero hb
  obtain ⟨ht,hd⟩ := h.speed w ho
  obtain ⟨y,f⟩ := signed_frame w.toChart j
  let l := w.scales na nb
  let Y := signProfile u y j
  have hn : Y 2*Y 3 = 1 := PhaseTest.profile_n u y
  have h2 : Y 2 = u.n := rfl
  have h19 : Y 19 = j := rfl
  have hD : At v (l.atW kt/w.t) (2*(j*u.n)) := by rw [w.kt_eq]; exact hd
  have hm' : l.order v dt = m*v.o u.k := by rw [← l.ord,w.dt_eq,div_mul_cancel₀ _ w.hk.ne']
  have hz' : l.order v rt = z*v.o u.k := by rw [← l.ord,w.rt_eq,div_mul_cancel₀ _ w.hk.ne']
  have H : Slots l v Small.joint (data u j) (points Y Small.raw (params Y j 0 m 0 0 0 z)) := by
    have H' := (frame f).slots w.toChart rfl hD (w.K_rate ht hm' (j*u.n))
      (w.K_rate ht hz' (j*u.n)) (X := kt) (X₀ := j*u.n) (P₀ := 1) (Q₀ := 1)
      (by rw [w.kt_eq]; exact h.tilt) (by rw [w.dt_eq]; exact at_self _ ha)
      (by rw [w.rt_eq]; exact at_self _ hb)
    simpa [points,Small.raw,Small.jn,Small.two,Code.num,Code.n,Code.J,Code.P,Code.B,
      Formula.val,params,h2] using! H'
  have hi := w.pentagon na nb la ua lb ub hs
  obtain ⟨eQ,eC,_⟩ := PhaseTest.signed_rows u h.sign
  exact Small.bad_pair (left_ne_zero_of_mul_eq_one hn) hm hsum
    (test_ok ch.qa (half_row ch.hq h.sign eQ) hi hn h19 h.sign H)
    (test_ok ch.ca (half_row ch.hc h.sign eC) hi hn h19 h.sign H)

end Pair

end

end QS.ClockCurve.Curve.ZeroPlace
