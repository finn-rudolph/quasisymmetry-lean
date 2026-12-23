module

public import QS.Lib.IndependentClockDimensionPolynomial
public import QS.Lib.IndependentClockDimensionAffine
public import QS.Lib.ActiveClockFieldLogSplit
import Mathlib.Tactic.Ring

/-! A derivation on a one-variable algebraic function field at infinity.
The derivative on the coefficients may have two bounded components.
Apply the logarithmic split from `ActiveClockField` to each component. -/

public section

namespace QS.IndependentClock.AtPole

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K]
  {E : IntermediateField ℝ K} {o : K → ℚ} {z a c : K} {D P J : K → K}

theorem chain (p : AtInfinity E z o) (hP : IsDerivOn E P) (hJ : IsDerivOn E J)
    (hd : IsDerivative D) (hc : ∀ t : ℝ, D (algebraMap ℝ K t) = 0)
    (he : ∀ t ∈ E, D t = P t+c*J t)
    (hb : OrdGe o c 0) (hz : OrdGe o (D z) (-1))
    (ha : IsAlgebraic (Extension E z) a) (hn : a ≠ 0) : OrdGe o (D a) (o a) := by
  obtain ⟨f,hf,h₁,hzf,hbf⟩ := p.extend_bound hP ha (E.zero_mem)
  obtain ⟨g,hg,h₂,hzg,hbg⟩ := p.extend_bound hJ ha (E.zero_mem)
  obtain ⟨l,hl,h₃,hzl,hbl⟩ := p.extend_bound (isDerivOn_zero E) ha (E.one_mem)
  rw [zero_mul] at hzf hzg
  rw [one_mul] at hzl
  let R := Extension (Extension E z) a
  let F := fun y => D y - (f y + c*g y + D z/z*l y)
  have hF : IsDerivInto R F := by
    constructor
    · intro x hx y hy
      unfold F
      rw [hd.add, hf.add _ hx _ hy, hg.add _ hx _ hy, hl.add _ hx _ hy]
      ring
    · intro x hx y hy
      unfold F
      rw [hd.mul, hf.mul _ hx _ hy, hg.mul _ hx _ hy, hl.mul _ hx _ hy]
      ring
    · intro t
      unfold F
      rw [hc, hf.const, hg.const, hl.const]; ring
  have h₀ : ∀ t ∈ Extension E z, F t = 0 := by
    intro t ht
    apply hF.eq_zero_of_mem_adjoin (S := insert z (E : Set K)) base_le _ ht
    rintro _ (rfl | h)
    · unfold F
      rw [hzf, hzg, hzl, div_mul_cancel₀ _ p.ne]; ring
    · unfold F
      rw [he _ h, h₁ _ h, h₂ _ h, h₃ _ h]; ring
  have h := hF.eq_zero_of_isAlgebraic base_le h₀ variable_mem ha
  unfold F at h
  rw [sub_eq_zero.mp h]
  have hz' := p.order.ge_div hz p.ne
  rw [p.pole, sub_self] at hz'
  exact p.order.ge_add (p.order.ge_add (hbf a variable_mem hn)
    ((p.order.ge_mul hb (hbg a variable_mem hn)).mono (by simp)))
    ((p.order.ge_mul hz' (hbl a variable_mem hn)).mono (by simp))

theorem scaled (p : AtInfinity E z o) (hd : IsDerivative D)
    (hc : ∀ t : ℝ, D (algebraMap ℝ K t) = 0)
    (he : ∀ y ∈ E, AffineOver E z (D y)) (hz : OrdGe o (D z) (-2))
    (ha : IsAlgebraic (Extension E z) a) (hn : a ≠ 0) :
    OrdGe o (z⁻¹*D a) (o a) := by
  have hq (y : K) (hy : y ∈ E) : Quad E z (D y) := by
    obtain ⟨b,hb,c,hc',h⟩ := he y hy
    exact Quad.of_eq (zero_mem _) hb hc' (by rw [h, zero_mul, zero_add])
  obtain ⟨A,P,J,s⟩ := Quad.split hd hc p.trans hq
  have hD : IsDerivative (fun y => z⁻¹*D y) := by
    constructor
    · intro x y; rw [hd.add, mul_add]
    · intro x y; rw [hd.mul]; ring
  have he' (y : K) (hy : y ∈ E) : z⁻¹*D y = P y+z⁻¹*J y := by
    obtain ⟨b,hb,c,hc',h⟩ := he y hy
    have hA := (s.read hy (zero_mem _) hb hc' (by rw [h, zero_mul, zero_add])).1
    rw [s.eq _ hy, hA, zero_mul, zero_add, mul_add, mul_left_comm, inv_mul_cancel₀ p.ne, mul_one]
  have hi := p.order.inv p.ne
  rw [p.pole, neg_neg] at hi
  exact chain p s.mid s.low hD (fun t => by rw [hc, mul_zero]) he'
    ((OrdGe.of_eq hi).mono (by norm_num))
    ((p.order.ge_mul (.of_eq hi) hz).mono (by norm_num)) ha hn

omit [CharZero K] in
theorem stable (hd : IsDerivative D) (hc : ∀ t : ℝ, D (algebraMap ℝ K t) = 0)
    (he : ∀ y ∈ E, AffineOver E z (D y)) (hz : D z ∈ algClosure (Extension E z)) :
    ∀ a ∈ algClosure (Extension E z), z⁻¹*D a ∈ algClosure (Extension E z) := by
  let L := algClosure (Extension E z)
  have hl := le_algClosure (Extension E z)
  have hm : z ∈ L := hl variable_mem
  have h : ∀ t ∈ Extension E z, D t ∈ L := by
    apply hd.adjoin_mem hl (fun t => by rw [hc]; exact zero_mem _)
    rintro _ (rfl | ht)
    · exact hz
    obtain ⟨b,hb,c,hc',eq⟩ := he _ ht
    rw [eq]
    exact L.add_mem (L.mul_mem (hl (base_le hb)) hm) (hl (base_le hc'))
  exact fun a ha => L.mul_mem (L.inv_mem hm) (hd.algebraic_mem hl h ha (mem_algClosure.mp ha))

end QS.IndependentClock.AtPole
