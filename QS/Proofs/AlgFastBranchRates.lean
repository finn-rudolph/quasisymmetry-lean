module

public import QS.Proofs.AlgFastBranchTransfer
public import QS.Lib.ParticularAlgConstants
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! A saddle cannot occur on a curve on which both coordinates vary.
The coefficient argument is adapted from ParticularAlgResidues.tied_rate.
Here the derivation acts on a subring and the two functions both vanish.
The two multipliers may include one zero. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

private theorem tie (D : Derivation ℂ A A) (χ : A →ₐ[ℂ] ℂ)
    (hD : ∀ x, χ (D x) = 0) (v : Valuation A Γ)
    (hv : ∀ x, v x ≤ 1) (hc : ∀ x, v x < 1 ↔ χ x = 0)
    {ι : Type} [DecidableEq ι] {S : Finset ι} {u L : ι → A} {i : ι}
    (hi : i ∈ S) (hm : ∀ j ∈ S, v (u j) ≤ v (u i)) (hn : 0 < v (u i))
    (hd : ∀ j, D (u j) = L j * u j)
    (hsep : ∀ j ∈ S, j ≠ i → v (u j) = v (u i) → χ (L j) ≠ χ (L i))
    {c : ι → A} (hci : χ (c i) ≠ 0) (he : ∑ j ∈ S, c j * u j = 0) : False := by
  let T := (S.erase i).filter fun j => v (u j) = v (u i)
  have ht : ∀ j ∈ T, χ (L j) ≠ χ (L i) := by
    intro j hj
    obtain ⟨hj, hvj⟩ := Finset.mem_filter.mp hj
    exact hsep j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1 hvj
  suffices h : ∀ U ⊆ T, ∀ (b : ι → A), χ (b i) ≠ 0 →
      (∀ j ∈ T, j ∉ U → χ (b j) = 0) → ∑ j ∈ S, b j * u j = 0 → False by
    exact h T (Finset.Subset.refl _) c hci (fun _ h₁ h₂ => (h₂ h₁).elim) he
  intro U
  induction U using Finset.induction_on with
  | empty =>
    intro _ b hb hzero hsum
    have hi' : v (b i * u i) = v (u i) := by
      rw [map_mul,(hv (b i)).eq_or_lt.resolve_right (mt (hc _).mp hb),one_mul]
    have hs : v (∑ j ∈ S, b j * u j) = v (b i * u i) := by
      refine v.map_sum_eq_of_lt (f := fun j => b j * u j) hi ?_
      intro j hj
      obtain ⟨hj, hji⟩ := Finset.mem_sdiff.mp hj
      rw [hi', map_mul]
      rcases (hm j hj).lt_or_eq with hlt | heq
      · exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (hv _)) hlt
      have htj : j ∈ T := Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => hji (Finset.mem_singleton.mpr h), hj⟩, heq⟩
      rw [heq]
      exact mul_lt_of_lt_one_left hn ((hc _).mpr (hzero j htj (Finset.notMem_empty _)))
    rw [hsum, map_zero, hi'] at hs
    exact hn.ne hs
  | @insert j U _ ih =>
    intro hU b hb hzero hsum
    let b' (k : ι) := D (b k) + b k * (L k - L j)
    have step (k : ι) : χ (b' k) = χ (b k) * (χ (L k) - χ (L j)) := by
      dsimp [b']
      rw [map_add,hD,map_mul,map_sub,zero_add]
    refine ih (Finset.Subset.trans (Finset.subset_insert _ _) hU) b' ?_ ?_ ?_
    · rw [step]
      exact mul_ne_zero hb (sub_ne_zero.mpr (ht j (hU (Finset.mem_insert_self _ _))).symm)
    · intro k hk hku
      rw [step]
      by_cases h : k = j
      · simp [h]
      simp [hzero k hk (by simp [h,hku])]
    · have hh := congrArg (fun x => D x - L j * x) hsum
      simp only [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, map_zero, mul_zero, sub_zero] at hh
      refine Eq.trans (Finset.sum_congr rfl ?_) hh
      intro k _
      dsimp [b']
      rw [D.leibniz, smul_eq_mul, smul_eq_mul, hd]
      ring

def Separate (a b : ℂ) : Prop := ∀ m n : ℕ, 0 < m → 0 < n → (m:ℂ) * a ≠ (n:ℂ) * b

private theorem distinct {x y : Γ} {a b : ℂ} (hx : 0 < x) (hx' : x < 1)
    (hy : 0 < y) (hy' : y < 1) (hs : Separate a b)
    {i j : Fin 2 →₀ ℕ} (hne : i ≠ j) (h : x^(i 0) * y^(i 1) = x^(j 0) * y^(j 1)) :
    (i 0:ℂ)*a + (i 1:ℂ)*b ≠ (j 0:ℂ)*a + (j 1:ℂ)*b := by
  have aux {i j : Fin 2 →₀ ℕ}
      (h : x^(i 0) * y^(i 1) = x^(j 0) * y^(j 1)) (hlt : i 0 < j 0)
      (he : (i 0:ℂ)*a + (i 1:ℂ)*b = (j 0:ℂ)*a + (j 1:ℂ)*b) : False := by
    have hgt : j 1 < i 1 := by
      by_contra! ht
      exact (ne_of_gt (mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
        ((pow_right_strictAnti₀ hx hx') hlt)
        ((pow_right_strictAnti₀ hy hy').antitone ht) zero_le (pow_pos hy _))) h
    apply hs (j 0-i 0) (i 1-j 1) (by omega) (by omega)
    rw [Nat.cast_sub hlt.le,Nat.cast_sub hgt.le]
    linear_combination -he
  intro he
  rcases lt_trichotomy (i 0) (j 0) with hlt|heq|hgt
  · exact aux h hlt he
  · rw [heq] at h
    have hh := (pow_right_strictAnti₀ hy hy').injective (mul_left_cancel₀ (pow_ne_zero _ hx.ne') h)
    exact hne (Finsupp.ext fun k => by fin_cases k <;> assumption)
  exact aux h.symm hgt he.symm

private theorem dx_pow (D : Derivation ℂ A A) {x a : A} (hx : D x = a*x) (n : ℕ) :
    D (x^n) = (n:A)*a*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,D.leibniz,smul_eq_mul,smul_eq_mul,ih,hx,Nat.cast_succ]
    ring

private theorem independent {x y a b : A} (D : Derivation ℂ A A) (χ : A →ₐ[ℂ] ℂ)
    (hD : ∀ x, χ (D x) = 0) (v : Valuation A Γ)
    (hv : ∀ x, v x ≤ 1) (hc : ∀ x, v x < 1 ↔ χ x = 0)
    (hx : 0 < v x) (hy : 0 < v y) (hx' : χ x = 0) (hy' : χ y = 0)
    (hdx : D x = a*x) (hdy : D y = b*y) (hs : Separate (χ a) (χ b)) :
    AlgebraicIndependent ℂ ![x,y] := by
  apply algebraicIndependent_iff.mpr
  intro p he
  by_contra hn
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at he
  let u (i : Fin 2 →₀ ℕ) := x^(i 0) * y^(i 1)
  let L (i : Fin 2 →₀ ℕ) := (i 0:A)*a + (i 1:A)*b
  have hu : ∀ i : Fin 2 →₀ ℕ, (∏ j, ![x,y] j ^ i j) = u i := by
    intro i
    simp [Fin.prod_univ_two,u]
  simp only [hu] at he
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image p.support (fun i => v (u i))
    (MvPolynomial.support_nonempty.mpr hn)
  have hu0 : 0 < v (u i) := by
    simp only [u,map_mul,map_pow]
    exact mul_pos (pow_pos hx _) (pow_pos hy _)
  refine tie D χ hD v hv hc hi hm hu0 (L := L) ?_ ?_ ?_ he
  · intro j
    dsimp [u,L]
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,dx_pow D hdx,dx_pow D hdy]
    ring
  · intro j _ hji hval
    simp only [u,map_mul,map_pow] at hval
    simp only [L,map_add,map_mul,map_natCast]
    exact distinct hx ((hc _).mpr hx') hy ((hc _).mpr hy') hs hji hval
  · rw [χ.commutes]
    exact MvPolynomial.mem_support_iff.mp hi

theorem separate_absurd (hd : DegreeOne K) {R : Subalgebra ℂ K} (D : Derivation ℂ R R)
    (χ : R →ₐ[ℂ] ℂ) (hD : ∀ x, χ (D x) = 0)
    {x y a b : R} (hx : x.val ≠ 0) (hy : y.val ≠ 0) (hx' : χ x = 0) (hy' : χ y = 0)
    (hdx : D x = a*x) (hdy : D y = b*y) (hs : Separate (χ a) (χ b)) : False := by
  let P : Ideal R.toSubring := RingHom.ker χ
  let _ : P.IsPrime := RingHom.ker_isPrime χ
  obtain ⟨V,hV,hP⟩ := centered R.toSubring P
  let v := V.valuation.comap R.toSubring.subtype
  have hle (x : R) : v x ≤ 1 := (V.valuation_le_one_iff _).mpr (hV x.property)
  have hai := independent D χ hD v hle (fun x => hP x) (V.valuation.pos_iff.mpr hx)
    (V.valuation.pos_iff.mpr hy) hx' hy' hdx hdy hs
  have hpair : AlgebraicIndependent ℂ (R.val ∘ ![x,y]) :=
    hai.map' (show Function.Injective R.val from Subtype.val_injective)
  have ht := hpair.transcendental_adjoin (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp)
  rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff] at ht
  exact ht (hd _ (hpair.transcendental 0) _)

end

end QS.ParticularAlg.Fast.Branch
