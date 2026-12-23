module

public import QS.Lib.IndependentClockDimensionFiniteRing
import QS.Lib.IndependentClockDimensionPartial
import QS.Lib.HorizonSectionApply
import QS.Lib.HorizonSectionCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The two H1 calculations are regularity in the tilt chart and
linear and quadratic ideal membership at the fixed section u=1.
Section.cancel transfers these memberships to the actual moving
specialization. The two constraints on the profile are coprime. -/

@[expose] public section

namespace QS.IndependentClock.Horizon

open ActiveClock ActiveClock.Polar

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {r : K}

def P (z : K) := 168096940864*z^2 + 480201974100*z + 235197037281

def Q (z : K) := 227240713397184*z^2 + 649687482039196*z + 318167615745387

variable [CharZero K]

theorem incompatible {z : K}
    (h : 168096940864*z^2 + 480201974100*z + 235197037281 = 0)
    (g : 227240713397184*z^2 + 649687482039196*z + 318167615745387 = 0) : False := by
  have h₁ : z*1391235612558093143296 = -572817939901131427776 := by
    linear_combination 2626514701*g-3550636146831*h
  have he := (eq_div_iff (by norm_num : (1391235612558093143296:K) ≠ 0)).mpr h₁
  rw [he] at h
  norm_num at h

/-- Lifting H1 at phase zero. In the fixed fiber, the linear rank gives the first four
memberships. The projection off the five old columns, applied to the first eight rows, gives
the last two. The identities are needed modulo the indicated ideals, including the changes to
the y column at arbitrary nearby phases. -/
theorem h1_section (p : Locus D x V) {R : Subring K} {δ : Derivation ℤ R R} {t : R}
    (h : Patch D x V R δ t) :
    let N := normal R x
    let E := errors R x
    (∀ z ∈ [A x,B x,S x,G x], OnSection t N (E ⊔ ideal R [y x]) z) ∧
    OnSection t (N*N) (E*N) (P (Conic.d x)*y x^2) ∧
    OnSection t (N*N) (E*N) (Q (Conic.d x)*y x^2) := by
  refine ⟨Fiber.linear_section p h Fiber.Test.verified,?_⟩
  simpa only [P,Q,Fiber.poly,Int.cast_ofNat] using
    Fiber.quadratic_sections p h Fiber.Test.verified

omit [CharZero K] in
private theorem coeff (p : Locus D x V) {a : K} (ha : D a = 0)
    (hy : y x/r ∉ V.nonunits) (hz : a*y x^2/r^2 ∈ V.nonunits) : a = 0 := by
  by_contra hn
  have hi := p.constants a⁻¹ (by rw [Derivation.leibniz_inv,ha,smul_zero])
  rw [mul_div_assoc,← div_pow] at hz
  have hh := Lift.mul_small hi hz
  rw [inv_mul_cancel_left₀ hn,V.mem_nonunits_iff,map_pow] at hh
  rw [V.mem_nonunits_iff] at hy
  exact (not_lt.mpr (one_le_pow₀ (le_of_not_gt hy))) hh

theorem exclude (p : Locus D x V) (l : Direction V x r) : False := by
  obtain ⟨R,_,δ,t,h⟩ := h1_chart p l
  obtain ⟨h₀,h₁,h₂⟩ := h1_section p h
  have ht : t.val ∈ V.nonunits := h.section_eq.symm ▸ p.ratio
  have hi := l.bound p h.bounded
  by_cases hy : y x/r ∈ V.nonunits
  · have hz (z) (hm : z ∈ [A x,B x,S x,G x]) : z/r ∈ V.nonunits :=
      (h₀ z hm).small h.transverse h.number h.stable hi (l.first p h.bounded hy) ht
    exact l.nonzero hy (hz _ (by simp)) (hz _ (by simp)) (hz _ (by simp)) (hz _ (by simp))
  have hc := Bounds.square hi
  have hj := l.second p h.bounded
  have hp := h₁.small h.transverse h.number h.stable.square hc hj ht
  have hq := h₂.small h.transverse h.number h.stable.square hc hj ht
  have hd := Conic.constant_d p.orbit
  have hc' (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  apply incompatible (z := Conic.d x)
  · change P (Conic.d x) = 0
    apply coeff p _ hy hp
    simp [P,Derivation.leibniz,Derivation.leibniz_pow,hd,hc']
  change Q (Conic.d x) = 0
  apply coeff p _ hy hq
  simp [Q,Derivation.leibniz,Derivation.leibniz_pow,hd,hc']

end QS.IndependentClock.Horizon
