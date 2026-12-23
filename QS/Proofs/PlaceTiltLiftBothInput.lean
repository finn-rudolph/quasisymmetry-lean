module

public import QS.Proofs.PlaceTiltLiftBothStart
public import QS.Lib.ParticularPlaceLargeBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Initial limits for the simultaneous case. The nonzero residue
of x/k fixes its order, hence also the residue of (p−x)/k. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Both

open scoped WithZero ComplexConjugate

variable {d : PressureData} {U : Set ℝ} {s : ℝ} {v : Valuation (d.germField s) ℤᵐ⁰}
  {A Z : ℂ}

theorem input (a : Orbit d U s) (hv : IsPlace v) (hk : 1 < v (d.coord s 0))
    (hx : HasLimit v ((d.coord s 0)⁻¹ * d.germX s) A)
    (hy : HasLimit v ((d.coord s 0)⁻¹ * d.coord s 3) Z)
    (hg : 4*A^2+Z^2 = 29/16) (ha : A^2 = -3711/57904) :
    ∃ S, Ratio A S ∧ RealParams (Lift.coefficients d s) ∧
      Base a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (Lift.coefficients d s) A (A*S) := by
  have na : A ≠ 0 := by rintro rfl; norm_num at ha
  have he := hx.unit hv na
  rw [← div_eq_inv_mul,map_div₀,div_eq_one_iff_eq (zero_lt_one.trans hk).ne'] at he
  have hp := hk.trans_eq he.symm
  have hh := (reg_pow ((limit_inv_pole hk).reg hv) 2).trans_lt hp
  have hord : ord v (d.germX s) = ord v (d.coord s 0) := by unfold ord; rw [he]
  have hq := (Face.raw_germ a.reg a.mem a.part a.rows.1 a.curve).1
  have L := high_limit a.motion (u := Rows.constants d s) rfl a.q hq a.c a.nonzero hv
    (.inr hk) hp hh (.inr (by decide : (0:ℚ) < 1)) (by rw [hord,div_self (ord_ne_of_pole hk)])
  obtain ⟨B,_,_,hb,_,_,hl⟩ := L.line_limits hk
    (L.spin_bound a.motion a.q a.c a.nonzero (ord_ne_of_pole hk))
  rw [a.motion.log_k,hb.unique hx hv] at hl
  let S := Z/A
  have hS : A*S = Z := by unfold S; field_simp
  have hs : 3711*S^2 = -119795 := by
    rw [← hS,mul_pow,ha] at hg
    linear_combination -57904*hg
  refine ⟨S,⟨ha,hs⟩,?_,?_⟩
  · intro i; simp [Lift.coefficients]
  · rw [hS]; exact base_of_orbit a hv hk na hx hl hy

end QS.PressurePlace.LiftJet.Line.Both
