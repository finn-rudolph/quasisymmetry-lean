module

public import QS.Proofs.IndependentClockDimensionPhasePlace
public import QS.Lib.IndependentClockDimensionLocus
import Mathlib.Tactic.Ring

/-! Specialize the first two harmonics and the tilt normal coordinates
in the refined valuation ring. -/

public section

namespace QS.IndependentClock

open Pressure TaylorField ActiveClock ActiveClock.Polar LaurentSeries MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {o : ℂ⸨X⸩ → ℚ}
  {V : ValuationSubring ℂ⸨X⸩}

theorem BoundaryPoint.pair {u} (p : BoundaryPoint d s o u V)
    (h : Chart d J s) {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s ∈ V ∧ taylorAt (d.modes.b j m) s ∈ V := by
  obtain ⟨z,hz,hz'⟩ := signed_pair h.regular h.center hj hm
  let a := taylorAt (d.modes.a j m) s
  let b := taylorAt (d.modes.b j m) s
  let i : ℂ⸨X⸩ := HahnSeries.C Complex.I
  have h₁ : a+i*b ∈ V := hz.symm ▸ V.toSubring.mul_mem (p.const z) (pow_mem p.phase m)
  have h₂ : a-i*b ∈ V := hz'.symm ▸ V.toSubring.mul_mem (p.const _) (pow_mem p.dual m)
  have h₃ : (2:ℂ⸨X⸩)⁻¹ ∈ V := by simpa only [map_inv₀,map_ofNat] using p.const ((2:ℂ)⁻¹)
  have h₄ : i⁻¹ ∈ V := by simpa only [map_inv₀] using p.const Complex.I⁻¹
  have ha := V.toSubring.mul_mem h₃ (V.toSubring.add_mem h₁ h₂)
  have hb := V.toSubring.mul_mem h₄ (V.toSubring.mul_mem h₃ (V.toSubring.sub_mem h₁ h₂))
  rw [show a+i*b+(a-i*b) = 2*a by ring,inv_mul_cancel_left₀ two_ne] at ha
  rw [show a+i*b-(a-i*b) = 2*(i*b) by ring,inv_mul_cancel_left₀ two_ne,
    inv_mul_cancel_left₀ (HahnSeries.C_ne_zero Complex.I_ne_zero)] at hb
  exact ⟨ha,hb⟩

theorem isotropic_excluded (h : Chart d J s) (m : NormPole d s o)
    (i : Slice.Isotropic (reals (base d s)) o (polarPoint d s)) : False := by
  let _ : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  let x := polarPoint d s
  have w : Shell.Site (reals (base d s)) o laurentD.intDeriv x 4 :=
    ⟨h.orbit,m,i.scale,h.ground⟩
  have hb : OrdGe o (Horizon.u x) 0 := by
    simpa only [neg_add_cancel] using!
      m.order.ge_mul (OrdGe.of_eq (m.order.inv i.scale.nz)) (i.scale.bound 5 (by decide))
  obtain ⟨V,p⟩ := boundary_point h m i.varies hb
  obtain ⟨r,l⟩ := Horizon.select w i p.refine p.inverse
  have h₁ := p.pair h (j := 1) (m := 1) (by decide) (by unfold TransportPairs.slot;decide)
  have h₂ := p.pair h (j := 2) (m := 2) (by decide) (by unfold TransportPairs.slot;decide)
  refine Horizon.exclude (D := laurentD.intDeriv)
    ⟨h.orbit,?_,i.scale.nz,p.ratio,p.inverse,?_,p.cosine,h₁.2,h₂.1,h₂.2⟩ l
  · intro z hz
    rw [(derivative_eq_zero_iff z).mp hz];exact p.const _
  apply p.refine
  have hk := w.base (pow_mem (w.ground 0 (by decide) (by decide) (by decide)
    (by decide) (by decide)) 2)
  rw [mul_comm]
  simpa only [zero_add] using! w.small.mul_ge m.order hk

end QS.IndependentClock
