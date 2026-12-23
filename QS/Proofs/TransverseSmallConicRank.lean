module

public import QS.Proofs.TransverseSmallConicRows
public import QS.Lib.IndependentClockDimensionAngularRank
import Mathlib.FieldTheory.Perfect
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Change charts on the full formal motion. The initial point can
have u = 0, but its velocity forces the series u to be nonzero.
The common rank theorem for `ParticularAlgebraicity` applies to the resulting normal system. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective.SmallConic

noncomputable section

variable {R K : Type} [Field R] [Field K] [Algebra R K]
  {D : Derivation R K K} {u t b a l c x n i : K}

/-- Homogeneous first variation, with both common scales held fixed. -/
structure System (D : Derivation R K K) (u t b a l c x n i : K) : Prop where
  conic : (b+2*t)^2 = 2*(u^2+t^2)
  du : D u = -(t*b)
  dt : D t = u*b
  db : D b = -(2*u*b)
  da : 2*D a = 4*u*a + u*x + (3*t+b)*n
  dl : 2*D l = u*b*x + (26*u^2-10*t^2-9*t*b-4*b^2)*n
  dc : D c = 2*(b+2*t)*(l-b*a)
  dx : D x = 2*t*n
  dn : D n = -(2*u*n)
  di : D i = 0
  pressure : row u t b a l c x n i = 0

namespace System

variable (s : System D u t b a l c x n i)
include s

/-- Only the two weight-two normals need division by u. This leaves
the logarithmic rate t b / u² in the normalized equations. -/
theorem chart [CharZero K] (hu : u ≠ 0) :
    IndependentClock.Direction.Normal (u⁻¹ • D.restrictScalars ℤ) (t/u) (b/u) (t*b/u^2) a (l/u) (c/u) x n i := by
  constructor
  · field_simp
    exact s.conic
  · change u⁻¹ * D (t/u) = _
    simp only [D.leibniz_div,smul_eq_mul,s.dt,s.du]
    field_simp
    ring
  · change u⁻¹ * D (b/u) = _
    simp only [D.leibniz_div,smul_eq_mul,s.db,s.du]
    field_simp
    ring
  · change 2*(u⁻¹ * D a + _) = _
    rw [show D a = _ from (eq_div_iff_mul_eq (two_ne_zero : (2:K) ≠ 0)).mpr
      ((mul_comm _ _).trans s.da)]
    field_simp
    ring
  · change 2*(u⁻¹ * D (l/u) + _) = _
    simp only [D.leibniz_div,smul_eq_mul,s.du]
    rw [show D l = _ from (eq_div_iff_mul_eq (two_ne_zero : (2:K) ≠ 0)).mpr
      ((mul_comm _ _).trans s.dl)]
    field_simp
    ring
  · change u⁻¹ * D (c/u) + _ = _
    simp only [D.leibniz_div,smul_eq_mul,s.dc,s.du]
    field_simp
    ring
  · change u⁻¹ * D x + _ = _
    rw [s.dx]
    field_simp
    ring
  · change u⁻¹ * D n + _ = _
    rw [s.dn]
    field_simp
  · change u⁻¹ * D i + _ = _
    rw [s.di,mul_zero,zero_add]
    field_simp
  rw [show IndependentClock.Direction.row (t/u) (b/u) a (l/u) (c/u) x n i =
      row u t b a l c x n i / u^3 by
    unfold IndependentClock.Direction.row row
    field_simp,s.pressure,zero_div]

/-- The derivative of b/u is b(tb−2u²)/u². In characteristic zero
this rules out algebraicity over the coefficient field. -/
theorem free [CharZero R] (hb : b ≠ 0) (ht : t*b-2*u^2 ≠ 0) :
    u ≠ 0 ∧ Transcendental R (b/u) := by
  have hu : u ≠ 0 := by
    intro he
    have e := s.du
    rw [he,map_zero] at e
    apply ht
    rw [he,zero_pow (by decide),mul_zero,sub_zero]
    exact neg_eq_zero.mp e.symm
  have hn : D (b/u) ≠ 0 := by
    simp only [D.leibniz_div,smul_eq_mul,s.db,s.du]
    rw [show u * -(2*u*b) - b * -(t*b) = b * (t*b-2*u^2) by ring]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hu)) (mul_ne_zero hb ht)
  refine ⟨hu,?_⟩
  intro halg
  have sep := PerfectField.separable_of_irreducible (minpoly.irreducible halg.isIntegral)
  have e := D.map_aeval (minpoly R (b/u)) (b/u)
  rw [minpoly.aeval,map_zero,smul_eq_mul] at e
  exact hn ((mul_eq_zero.mp e.symm).resolve_left
    (sep.aeval_derivative_ne_zero (minpoly.aeval R (b/u))))

theorem vanish [CharZero R] [CharZero K] (hb : b ≠ 0) (ht : t*b-2*u^2 ≠ 0)
    (hi : n = 0 → i = 0) : a = 0 ∧ l = 0 ∧ c = 0 ∧ x = 0 ∧ n = 0 := by
  obtain ⟨hu,hm⟩ := s.free hb ht
  obtain ⟨hn,hx,h⟩ := (s.chart hu).angular_rank (π := RingHom.id K)
    (fun _ hz => isUnit_iff_ne_zero.mpr hz) hm
  obtain ⟨ha,hl,hc⟩ := h (hi hn)
  exact ⟨ha,(div_eq_zero_iff.mp hl).resolve_right hu,
    (div_eq_zero_iff.mp hc).resolve_right hu,hx,hn⟩

end System
end
end QS.RankTransverse.V.Fast.Projective.SmallConic
