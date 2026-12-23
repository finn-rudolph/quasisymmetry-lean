module

public import QS.Proofs.AlgFastBranchCompletion
public import QS.Proofs.AlgFastBranchField
public import QS.Lib.ParticularAlgConstants
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Ring

/-! The degree-zero field has transcendence degree at most one.
Two independent functions there would supply a cubic number of
independent jets by shifting a rectangle of monomials by powers of z. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

open Module

private theorem powers {K L : Type} [Field K] [Field L] [Algebra K L] {x : L}
    (hx : Transcendental K x) {n : ℕ} (c : Fin n → K)
    (h : ∑ i, algebraMap K L (c i) * x ^ i.val = 0) (j : Fin n) : c j = 0 := by
  let f := ∑ i, Polynomial.monomial i.val (c i)
  have he : f = 0 := by
    apply (transcendental_iff_injective.mp hx)
    simpa only [f,map_sum,Polynomial.aeval_monomial,map_zero] using h
  have hc := congrArg (fun p : Polynomial K => p.coeff j.val) he
  simp only [f, Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hc
  rw [Finset.sum_eq_single j] at hc
  · simpa using hc
  · intro i _ hij
    exact Polynomial.coeff_monomial_of_ne _ (fun e => hij (Fin.ext e.symm))
  · simp

private theorem rectangle {L : Type} [Field L] [Algebra ℂ L] {x y : L}
    (hx : Transcendental ℂ x) (hy : Transcendental (IntermediateField.adjoin ℂ {x}) y)
    {n : ℕ} (c : Fin n × Fin n → ℂ)
    (h : ∑ ij, c ij • (x ^ ij.2.val * y ^ ij.1.val) = 0) (ij : Fin n × Fin n) : c ij = 0 := by
  let B := IntermediateField.adjoin ℂ ({x} : Set L)
  let t : B := ⟨x, IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _)⟩
  let d (i : Fin n) : B := ∑ j : Fin n, algebraMap ℂ B (c (i,j)) * t ^ j.val
  have hd (i : Fin n) :
      algebraMap B L (d i) = ∑ j : Fin n, algebraMap ℂ L (c (i,j)) * x ^ j.val := by
    unfold d
    simp only [map_sum,map_mul,map_pow,← IsScalarTower.algebraMap_apply ℂ B L]
    rfl
  have hz : ∑ i, algebraMap B L (d i) * y ^ i.val = 0 := by
    rw [Fintype.sum_prod_type] at h
    simpa only [hd,Finset.sum_mul,mul_assoc,Algebra.smul_def] using h
  have hu := congrArg (algebraMap B L) (powers hy d hz ij.1)
  rw [hd, map_zero] at hu
  exact powers hx _ hu ij.2

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]

theorem Weight.sum {D : Derivation ℂ A A} {a : ℂ} {ι : Type} (s : Finset ι) {f : ι → A}
    (hf : ∀ i, Weight D a (f i)) : Weight D a (∑ i ∈ s, f i) :=
  Submodule.sum_mem _ fun i _ => hf i

theorem Weight.homogenize {D : Derivation ℂ A A} {a : ℂ} {x y : A}
    (hx : Weight D a x) (hy : Weight D a y) {n : ℕ} (i : Fin n) :
    Weight D (n*a) (x^i.val*y^(n-i.val)) := by
  have he : (i.val:ℂ)*a + ((n-i.val : ℕ) : ℂ)*a = (n:ℂ)*a := by
    rw [← add_mul,← Nat.cast_add, Nat.add_sub_of_le i.isLt.le]
  exact he ▸ (hx.pow _).mul (hy.pow _)

namespace Fixed

/-- Quadratic growth at a surface point. -/
def Surface (p : Fixed A) : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, finrank ℂ (A ⧸ p.m^n) ≤ C*n^2

variable {p : Fixed A}

theorem Positive.separate (h : p.Positive) (N l m : ℕ) (hl : l+m ≤ N)
    (f : Fin m → p.Ring) (hw : ∀ i, Weight p.Δ ((l+i.val : ℕ) : ℂ) (f i))
    (hs : ∑ i, p.ev N (f i) = 0) (i : Fin m) : f i = 0 := by
  let _ := p.finite N
  apply h.detect (show l+i.val < N by omega) (fun n =>
    (hw i).map (p.ev n).toLinearMap (fun _ => rfl))
  have he := congrArg (proj (p.jet N) ((l+i.val : ℕ) : ℂ)) hs
  rw [map_zero, map_sum, Finset.sum_eq_single i] at he
  · exact (((hw i).map (p.ev N).toLinearMap (E := p.jet N) (fun _ => rfl)).proj_same).symm.trans he
  · intro j _ hji
    apply ((hw j).map (p.ev N).toLinearMap (E := p.jet N) (fun _ => rfl)).proj_ne
    exact Nat.cast_injective.ne fun e => hji (Fin.ext (Nat.add_left_cancel e))
  · simp

/-- The cubic family of jets arises by a common shift and clearing
homogeneous denominators. No transcendence claim about the fraction
field of the full completion is required. -/
theorem Positive.count (h : p.Positive) (σ : p.Ring →ₐ[ℂ] K)
    (z : p.Ring) (hz : Weight p.Δ 1 z) (hn : σ z ≠ 0)
    (n l : ℕ) (f : Fin n × Fin n → p.Ring)
    (hw : ∀ i, Weight p.Δ l (f i)) (hi : LinearIndependent ℂ (fun i => σ (f i))) :
    n^3 ≤ finrank ℂ (A ⧸ p.m^(l+n)) := by
  let _ := p.finite (l+n)
  let g (ij : Fin n × Fin n × Fin n) := p.ev (l+n) (z^ij.1.val*f ij.2)
  have hli : LinearIndependent ℂ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ij
    let u (i : Fin n) := z^i.val * ∑ j, c (i,j) • f j
    have hu (i : Fin n) : Weight p.Δ ((l+i.val : ℕ) : ℂ) (u i) := by
      rw [Nat.cast_add,add_comm]
      have hx : Weight p.Δ i.val (z^i.val) := by simpa using hz.pow i.val
      exact hx.mul (Weight.sum _ (fun j => (hw j).smul _))
    have ht : ∑ i, p.ev (l+n) (u i) = 0 := by
      rw [Fintype.sum_prod_type] at hc
      simpa only [u,Finset.mul_sum,mul_smul_comm,map_sum,map_smul,g] using hc
    have he := congrArg σ (h.separate _ _ _ le_rfl u hu ht ij.1)
    simp only [u,map_mul,map_pow,map_sum,map_smul,map_zero] at he
    exact Fintype.linearIndependent_iff.mp hi (fun j => c (ij.1,j))
      ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hn)) ij.2
  simpa [pow_succ,mul_assoc] using hli.fintype_card_le_finrank

omit [Algebra ℂ K] in
private theorem frac_pow {α β x : K} (he : α = x*β) {n : ℕ} (j : Fin n) :
    α^j.val * β^(n-j.val) = x^j.val * β^n := by
  rw [he,mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le j.isLt.le]

theorem Positive.degree (h : p.Positive) (hs : p.Surface) (b : Component p.Ring K)
    (he : b.D = p.Δ) : DegreeOne b.field := by
  intro x hx y
  by_contra hy
  obtain ⟨r,a,c,ha,hc,hc₀,ex⟩ := (show b.Ratio x from x.property)
  obtain ⟨s,d,e,hd,he',he₀,ey⟩ := (show b.Ratio y from y.property)
  obtain ⟨C,hC⟩ := hs
  let M := r+s+1
  let n := C*M^2+1
  let f (ij : Fin n × Fin n) := (a^ij.2.val*c^(n-ij.2.val)) * (d^ij.1.val*e^(n-ij.1.val))
  have hw (ij) : Weight p.Δ ((n*(r+s):ℕ) : ℂ) (f ij) := by
    rw [← he,Nat.cast_mul,Nat.cast_add r s,mul_add]
    exact (ha.homogenize hc ij.2).mul (hd.homogenize he' ij.1)
  have hi : LinearIndependent ℂ (fun i => b.σ (f i)) := by
    rw [Fintype.linearIndependent_iff]
    intro w hw' i
    apply rectangle hx hy w _ i
    apply (show Function.Injective b.field.val from Subtype.val_injective)
    rw [map_zero]
    apply mul_right_cancel₀ (mul_ne_zero (pow_ne_zero n hc₀) (pow_ne_zero n he₀))
    rw [zero_mul, map_sum, Finset.sum_mul]
    refine Eq.trans (Finset.sum_congr rfl ?_) hw'
    intro j _
    simp only [f,map_smul,map_pow,map_mul,frac_pow ex j.2,frac_pow ey j.1,
      smul_mul_assoc]
    rw [mul_mul_mul_comm]
    rfl
  have hz : Weight p.Δ 1 b.z := by
    rw [← he]
    exact .eigen (by rw [b.first,one_smul])
  have hh := (h.count b.σ b.z hz b.regular n (n*(r+s)) f hw hi).trans (hC _)
  have hp : 0 < n := Nat.succ_pos _
  have ht : n ≤ C*M^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hp 2)
    calc
      n*n^2 = n^3 := by ring
      _ ≤ _ := hh
      _ = (C*M^2)*n^2 := by unfold M; ring
  exact (Nat.not_succ_le_self _) ht

end Fixed

end

end QS.ParticularAlg.Fast.Branch
