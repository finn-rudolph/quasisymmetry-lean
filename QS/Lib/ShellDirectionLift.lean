module

public import QS.Lib.ShellDirectionCut
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Lift the weight-15 spanning identity to six variables. The only new
generator is the linear section H. Take the homogeneous component *after*
discarding the eight remainders, so the cut certificate may return ideal
memberships with arbitrary multiplier degrees. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open MvPolynomial Pole.Formula

abbrev Poly := MvPolynomial (Fin 6) ℚ

def w (i : Fin 6) : ℕ := if i = 5 then 2 else 1

abbrev Hom (f : Poly) (n : ℕ) := IsWeightedHomogeneous w f n

def H : Poly := X 4 - (X 0 + X 2)

def tuple {R : Type*} (x u v a b s : R) : Fin 6 → R := ![x,u,v,a,b,s]

def J (n : Fin 10) : Poly :=
  value (slots (X 0) (X 1) (X 2) (X 3) (X 4) (X 5)) (Lie.jet n.val)

def remainder (c : Fin 8 → ℚ) : Poly := rest c (X 0) (X 1) (X 2) (X 3) (X 5)

section
variable {R : Type*} [CommRing R] [Algebra ℚ R]

private theorem map_slots (φ : Poly →ₐ[ℚ] R) :
    φ ∘ slots (X 0) (X 1) (X 2) (X 3) (X 4) (X 5) =
    slots (φ (X 0)) (φ (X 1)) (φ (X 2)) (φ (X 3)) (φ (X 4)) (φ (X 5)) := by
  funext i
  simp only [Function.comp_apply, slots]
  split <;> simp

theorem eval_J (z : Fin 6 → R) (i : Fin 10) :
    aeval z (J i) = value (slots (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) (Lie.jet i.val) := by
  unfold J
  rw [← AlgHom.coe_toRingHom, Lie.map]
  change value ((aeval z : Poly →ₐ[ℚ] R) ∘ _) _ = _
  rw [map_slots]
  simp only [aeval_X]

theorem eval_remainder (z : Fin 6 → R) (c : Fin 8 → ℚ) :
    aeval z (remainder c) = rest c (z 0) (z 1) (z 2) (z 3) (z 5) := by
  simp only [remainder,rest,map_add,map_mul,map_pow,AlgHom.commutes,aeval_X]
end

private def restrict : Poly →ₐ[ℚ] Cut :=
  aeval (tuple (X 0) (X 1) (X 2) (X 3) (X 0 + X 2) (X 4))

private def extend : Cut →ₐ[ℚ] Poly := aeval ![X 0,X 1,X 2,X 3,X 5]

private theorem inverse : restrict.comp extend = AlgHom.id ℚ Cut := by
  ext i
  fin_cases i <;> simp [restrict,extend,tuple]

private theorem kernel (p : Poly) (hp : restrict p = 0) : ∃ g, p = g * H := by
  have hv (i : Fin 6) : ∃ g, X i - extend (restrict (X i)) = g * H := by
    refine ⟨if i = 4 then 1 else 0,?_⟩
    fin_cases i <;> simp [restrict,extend,tuple,H]
  suffices ∃ g, p - extend (restrict p) = g * H by simpa [hp] using this
  clear hp
  induction p using MvPolynomial.induction_on with
  | C r => exact ⟨0,by simp [restrict,extend]⟩
  | add p q hp hq =>
    obtain ⟨g,hg⟩ := hp
    obtain ⟨k,hk⟩ := hq
    refine ⟨g+k,?_⟩
    simp only [map_add]
    linear_combination hg + hk
  | mul_X p i hp =>
    obtain ⟨g,hg⟩ := hp
    obtain ⟨k,hk⟩ := hv i
    refine ⟨g*X i + extend (restrict p)*k,?_⟩
    simp only [map_mul]
    linear_combination X i*hg + extend (restrict p)*hk

private theorem homogeneous_restrict {p : Poly} (hp : Hom p 15) :
    IsWeightedHomogeneous weight (restrict p) 15 := by
  have hv (i : Fin 6) :
      IsWeightedHomogeneous weight (tuple (X 0 : Cut) (X 1) (X 2) (X 3) (X 0 + X 2) (X 4) i)
        (w i) := by
    have h := isWeightedHomogeneous_X ℚ weight
    fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 3
    · exact (h 0).add (h 2)
    · exact h 4
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero => rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _
  | add p q _ _ hp hq => rw [map_add]; exact hp.add hq
  | monomial d r hd =>
    rw [restrict,aeval_monomial,← hd,Finsupp.weight_apply]
    apply IsWeightedHomogeneous.C_mul
    exact IsWeightedHomogeneous.prod d.support _ _ fun i _ => (hv i).pow _

/-- The exact input from `cut_span`. This separates the geometric implication from the matrix
calculation. -/
def CutSpans : Prop :=
  ∀ d : Fin 5 →₀ ℕ, Finsupp.weight weight d = 15 →
    ∃ c : Fin 8 → ℚ, monomial d (1 : ℚ) - rest c (X 0) (X 1) (X 2) (X 3) (X 4) ∈
      Ideal.span (Set.range cutJet)

private theorem span (hc₀ : CutSpans) {p : Cut} (hp : IsWeightedHomogeneous weight p 15) :
    ∃ c, p - restrict (remainder c) ∈ Ideal.span (Set.range cutJet) := by
  induction hp using IsWeightedHomogeneous.induction_on with
  | zero =>
    refine ⟨0,?_⟩
    simp [remainder,rest]
  | add p q _ _ hp hq =>
    obtain ⟨c,hc⟩ := hp
    obtain ⟨d,hd⟩ := hq
    have he : remainder (c+d) = remainder c + remainder d := by
      simp only [remainder,rest,Pi.add_apply,map_add]
      ring
    exact ⟨c+d,by rw [he,map_add,add_sub_add_comm];exact Ideal.add_mem _ hc hd⟩
  | monomial d r hd =>
    obtain ⟨c,hc⟩ := hc₀ d hd
    have he : remainder (r • c) = C r * remainder c := by
      simp only [remainder,rest,Pi.smul_apply,smul_eq_mul,map_mul,algebraMap_eq]
      ring
    refine ⟨r • c,?_⟩
    have hr := Ideal.mul_mem_left _ (C r : Cut) hc
    rw [mul_sub,C_mul_monomial,mul_one] at hr
    rw [he,map_mul,restrict,aeval_C,algebraMap_eq]
    change monomial d r - C r * aeval _ (remainder c) ∈ _
    rw [eval_remainder]
    exact hr

theorem lift (hc₀ : CutSpans) {p : Poly} (hp : Hom p 15) :
    ∃ c g, ∃ q : Fin 10 → Poly, p - remainder c = g * H + ∑ i, q i * J i := by
  obtain ⟨c,hc⟩ := span hc₀ (homogeneous_restrict hp)
  obtain ⟨r,hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
  have hJ (i) : restrict (J i) = cutJet i := eval_J _ _
  have hq (i) : restrict (extend (r i)) = r i :=
    DFunLike.congr_fun inverse (r i)
  have hk : restrict (p - remainder c - ∑ i, extend (r i) * J i) = 0 := by
    simp only [map_sub,map_sum,map_mul,hq,hJ,hr,sub_self]
  obtain ⟨g,hg⟩ := kernel _ hk
  exact ⟨c,g,fun i => extend (r i),sub_eq_iff_eq_add.mp hg⟩

end
end QS.IndependentClock.Shell.Direction
