module

public import QS.Proofs.TransversePolarJets
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Differentiate the actual Q equation, before using the angular equation or the quartic. In
particular this calculation does not use the differentiation lemma that takes a full Polar
record. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Projective

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F] {z : Jet F}

/-- Keep the explicit witnesses in the proof of `radialLow` in
TransverseAlgTerms to differentiate the equation without assuming Polar. -/
theorem radialIdentity (h : Correct z) :
    radialError z = radialFirst z - z.G⁻¹ * radialSecond z := by
  have eq := Tilt.radial h
  have dg := normRate h.spin
  have ddg := congrArg z.D dg
  rw [h.der.mul,h.der.mul,h.der.ofNat] at ddg
  conv at ddg => rhs; rw [dg]
  have area : Tilt.area z = angular z*z.G := (div_mul_cancel₀ _ h.spin).symm
  rw [ddg,dg,area] at eq
  apply mul_left_cancel₀ h.spin
  rw [mul_sub z.G (radialFirst z),← mul_assoc z.G z.G⁻¹,mul_inv_cancel₀ h.spin]
  simp only [radialError,principalA,radialFirst,radialSecond,Tilt.low] at eq ⊢
  linear_combination eq/4

set_option maxHeartbeats 1500000 in -- check both differentiated Q remainders by weight
private theorem differentiatedTerms (h : Correct z) :
    Term z 2 (z.D (radialFirst z)) ∧
    Term z 3 (2*radial z*radialSecond z - z.D (radialSecond z)) := by
  obtain ⟨hp,ht⟩ := component_rates h.toFlow h.spin
  have hp₂ := (components₂ h.toFlow h.spin).1
  have hu := radialTerm h
  simp only [radialFirst,radialSecond,Tilt.d,h.der.add,h.der.sub,h.der.mul,
    h.der.div_ofNat,h.der.ofNat,h.der.const,h.der.sq,h.dK,h.dr,h.dX]
  rw [hp₂,hp,ht,← second]
  simp only [radial₂,angular₂]
  constructor
  all_goals ring_nf
  all_goals repeat' first | apply Term.add | apply Term.sub
  all_goals apply Term.mono
  all_goals
    repeat' first
    | apply Term.mul | apply Term.pow | apply Term.frac | apply Term.minus
    | apply Term.num | apply Term.real
    | exact Term.x | exact Term.p | exact Term.t | exact Term.a | exact Term.b
    | exact Term.s | exact Term.k | exact Term.r | exact Term.one | exact hu | decide

theorem radialError_diff (h : Correct z) : Lower z 2 (z.D (radialError z)) := by
  obtain ⟨hf,hg⟩ := differentiatedTerms h
  refine ⟨_,_,hf,hg,?_⟩
  rw [radialIdentity h,h.der.sub,h.der.mul,dm h.toFlow h.spin]
  ring

/-- D²α differs from its principal value by the differentiated radial
error and the corrections to DX and Dα in the chain rule. -/
theorem accelerationLow (h : Correct z) : Lower z 2 (accelerationError z) := by
  have dx : Term z 1 (2*z.r*z.T - z.r^2) :=
    (((Term.num 2).mul .r).mul .t).sub Term.r.sq.up
  have da : Term z 1 ((z.X+4*z.p-8*radial z)/2) :=
    ((Term.x.add ((Term.num 4).mul .p)).sub ((Term.num 8).mul .a)).frac 2
  have eq : accelerationError z = z.D (radialError z) +
      (2*z.r*z.T-z.r^2)*(z.p+radial z) + radialError z*((z.X+4*z.p-8*radial z)/2) := by
    simp only [accelerationError,principalDA,radialError,principalA,h.der.sub,
      h.der.add,h.der.mul,h.der.ofNat,h.der.sq,h.dX,(component_rates h.toFlow h.spin).1]
    ring
  rw [eq]
  exact ((radialError_diff h).add (dx.mul (Term.p.add .a)).lower).add ((radialLow h).mul da)

end

end QS.RankTransverse.V.Fast.Projective
