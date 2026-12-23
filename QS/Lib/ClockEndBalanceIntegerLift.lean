module

public import QS.Lib.ClockEndBalanceIntegerProduct
public import QS.Lib.ClockCurveExclusionJetIter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! The projected Riccati identities. The saturation term K⁻²
has index four in divergent spin and two in bounded spin. -/

@[expose] public section

namespace QS.ClockCurve.Curve.IntegerJet

open ActiveClock IntermediateField LaurentSeries TaylorField MomentField

noncomputable section

variable {u : Curve} {w : EndPlace u} {m d : ℕ} {x y : Ser} (J : IntegerJet w m d)

theorem pow_coeff (k j : ℕ) : J.coeff j (J.H^k) = if j = k then 1 else 0 := by
  induction k generalizing j with
  | zero => simpa using J.constant 1 j
  | succ k ih =>
    rw [pow_succ']
    cases j with
    | zero => exact J.shift_zero (J.good_H.pow k).reg
    | succ j => rw [J.shift,ih]; simp

theorem order_two {a : ℂ} (L : IntegerJet w 2 2) (hx : x ∈ u.E)
    (hh : OrdGe w.o (x-c a) (-2*w.o u.k)) : L.Good x := by
  have ho : L.ord = -2*w.o u.k := by rw [ord,Nat.cast_ofNat]
  have hr : (x-c a)/L.H ∈ w.reg :=
    (w.law.ge_div hh L.nz).mono (by rw [L.order,ho,sub_self])
  obtain ⟨b,hb⟩ := w.regular_value (div_mem (sub_mem hx (C_mem _ _)) L.alg) hr
  have hv := Higher.mul_ge hb w.law (OrdGe.of_eq L.order)
  rw [sub_mul,div_mul_cancel₀ _ L.nz,zero_add] at hv
  have he : L.cut = L.ord := by rw [cut,Nat.cast_ofNat]; ring
  rw [← he] at hv
  exact ⟨a,b,_,hv,by ring⟩

structure Ready (y : Ser) : Prop where
  tilt : J.Good u.x
  speed : J.Good u.P
  spin : J.Good y
  scale : u.Y/u.K = J.H*y
  sat : u.K⁻¹^2 = J.H^(4/m)

namespace Ready

variable {J} (h : J.Ready y)
include h

theorem p : J.Good u.p := by rw [u.pn]; exact h.speed.add h.tilt

theorem jets (hx : J.Good x) (he : x ∈ u.E) (l : ℕ) :
    J.Good ((derivative ℂ)^[l] x) := by
  induction l with
  | zero => exact hx
  | succ l ih =>
    rw [Function.iterate_succ_apply']
    exact ih.D (Expansion.mem_iter he _) h.speed

theorem riccati {j : ℕ} (hj : j+1 ≤ d) :
    (∑ i ∈ Finset.range (j+2), (-(m:ℂ)*i*J.coeff i u.x)*J.coeff (j+1-i) u.P) =
    (∑ i ∈ Finset.range (j+2), J.coeff i u.x*J.coeff (j+1-i) u.x) -
      u.n^2*(if j+1 = 4/m then 1 else 0) + 2*u.n*J.coeff j y := by
  rw [← J.coeff_D hj h.tilt u.state.2.2.2.1 h.speed,← J.product hj h.tilt h.tilt,u.Dx,← pow_two]
  have he : 2*c u.n*u.Y/u.K = c (2*u.n)*(J.H*y) := by rw [← h.scale,map_mul,map_ofNat]; ring
  rw [he,h.sat,← map_pow, J.add,J.add,J.mul_c,J.mul_c,J.shift,J.sub,J.pow_coeff,
    show J.coeff (j+1) 1 = 0 by simpa using J.constant 1 (j+1)]
  ring

end Ready

end

end QS.ClockCurve.Curve.IntegerJet
