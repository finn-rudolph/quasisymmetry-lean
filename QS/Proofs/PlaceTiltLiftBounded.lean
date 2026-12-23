module

public import QS.Proofs.PlaceTiltLiftCompare
public import QS.Lib.ParticularPlaceTilt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The error estimates used by compactness. After determining two
coefficients, advance once more to exclude any remaining order below
three. No equation for the value of the third coefficient is needed. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Bounded

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {A r u : ℂ} {b c t : Triple ℂ}

theorem errors
    (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) A 0 ⟨0,0,r⟩ nil c 2 0 1 0)
    (m : Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) A 0 ⟨0,0,r⟩ c t 3 0 0 1)
    (hU : c.U = 0) (hd : c.X - c.V = u * A) :
    Tilt.Lift v (A^2) r u k x (p-x) Y := by
  have hk := l.src.motion.nk
  have hv := l.src.place
  have ht := ((read m.frame.nf).mpr m.spin).reg hv
  have hx := ((read l.frame.nf).mpr l.tilt).reg hv
  have hp := ((read l.frame.nf).mpr l.speed).reg hv
  have hX := ((read m.frame.nf).mpr m.tilt).reg hv
  have hP := ((read m.frame.nf).mpr m.speed).reg hv
  have hL : v ((p-x)/k) ≤ 1 := by rw [div_eq_inv_mul]; exact l.src.speed.reg hv
  have hs : v (k*((p-x)-algebraMap ℂ F A*k)) ≤ 1 := by
    convert hp using 2
    simp [base]
    field_simp
  refine ⟨?_,?_,hL,?_,?_⟩
  · convert ht using 2
    simp [base,hU]
    field_simp
  · convert v.map_sub_le hx hp using 2
    simp [base]
    field_simp
    ring
  · convert reg_mul hs (v.map_add_le hL (hv.const_le A)) using 2
    rw [map_pow]
    field_simp
    ring
  · have hh : v ((p-x) - algebraMap ℂ F A*k) ≤ 1 := by
      simpa only [← mul_assoc,inv_mul_cancel₀ hk,one_mul] using reg_mul l.src.sz.le hs
    convert v.map_sub_le (v.map_sub_le hX hP) (reg_mul (hv.const_le u) hh) using 2
    have he := congrArg (algebraMap ℂ F) hd
    rw [map_sub,map_mul,sub_eq_iff_eq_add] at he
    simp [base,he]
    field_simp
    ring

theorem at_pole (l : Base h v x p Y e A 0) (hy : casesY (A^2)) :
    e 26 = 0 ∧ Tilt.Lift v (A^2) (spin e (A^2)) (diff e (A^2) (spin e (A^2))) k x (p-x) Y := by
  have hf : Free h v x p Y e A 0 := free hy
  obtain ⟨⟨a,b,r⟩,h₁⟩ := levelOne l hf
  obtain ⟨hb,ha,hv⟩ := first_compat hy h₁
  change a = 0 at ha
  change b = 0 at hv
  subst a b
  have ht := spin_value hy hb h₁
  subst r
  obtain ⟨c,h₂⟩ := levelTwo h₁ hf
  obtain ⟨hu,-,hd⟩ := second_values hy hb h₂
  obtain ⟨_,h₃⟩ := levelThree h₂ hf
  exact ⟨hb,errors h₂ h₃ hu hd⟩

end QS.PressurePlace.LiftJet.Line.Bounded
