module

public import QS.Lib.ParticularAlgFree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p : Germ} {δ : Derivation ℂ Germ Germ}
  {A : Subalgebra ℂ Germ}

structure Fading (k : Germ) (V : ValuationSubring Germ)
    (δ : Derivation ℂ Germ Germ) (A : Subalgebra ℂ Germ) : Prop where
  base : ∀ a ∈ alg k, a ∈ A
  small : ∀ a ∈ A, δ a ∈ A ∧ V.valuation (δ a) < 1

variable (h : Fading k V δ A)

include h in
theorem Fading.residue {a : Germ} {c : ℂ} (ha : a ∈ A)
    (he : V.valuation (a-algebraMap ℂ Germ c) < 1) : Res δ V.valuation a c := by
  apply Evanescent.stable
  have hr : a-algebraMap ℂ Germ c ∈ A := sub_mem ha (A.algebraMap_mem _)
  suffices ∀ n : ℕ, δ^[n] (a-algebraMap ℂ Germ c) ∈ A ∧
      V.valuation (δ^[n] (a-algebraMap ℂ Germ c)) < 1 from fun n => (this n).2
  intro n
  induction n with
  | zero => exact ⟨hr,he⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact h.small _ ih.1

include h in
theorem Fading.horiz (v : Pole k x V) {a : Germ} (ha : a ∈ alg k) :
    Res δ V.valuation (δ a * a⁻¹) 0 := by
  have he := h.small a (h.base _ ha)
  apply h.residue (mul_mem he.1 (h.base _ (inv_mem ha)))
  rw [map_zero,sub_zero,map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (v.base (inv_mem ha)).le) he.2

private theorem prod (x H : Germ) (h : δ x = H*x) (n : ℕ) :
    δ (x^n) = algebraMap ℂ Germ (n : ℂ)*H*x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,δ.leibniz,smul_eq_mul,smul_eq_mul,Nat.cast_succ,map_add,map_one]
    linear_combination x^n*h + x*ih

private theorem term (x p a L U : Germ) (hx : δ x = L*x) (hp : δ p = U*p)
    (m n : ℕ) :
    1 * δ (a * (x^m * p^n)) = (δ a*a⁻¹ +
      (algebraMap ℂ Germ (m : ℂ)*L + algebraMap ℂ Germ (n : ℂ)*U)) * (a * (x^m*p^n)) := by
  by_cases hn : a = 0
  · simp [hn]
  rw [one_mul,δ.leibniz,δ.leibniz,prod _ _ hx,prod _ _ hp,smul_eq_mul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul]
  field_simp
  ring

include h in
theorem Fading.transcendental {L U : Germ} (v : Pole k x V) (hp : p ≠ 0)
    (hx : δ x = L*x) (hp' : δ p = U*p)
    (hl : Res δ V.valuation L 0) (hu : Res δ V.valuation U 1) :
    Transcendental (extended k x) p := by
  let z : Fin 2 → Germ := ![x,p]
  have hai : AlgebraicIndependent (alg k) z := by
    apply algebraicIndependent_iff.mpr
    intro f he
    by_contra hn
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq'] at he
    let a (i : Fin 2 →₀ ℕ) := algebraMap (alg k) Germ (f.coeff i)
    have ha (i) : a i ∈ alg k := (f.coeff i).property
    have ha' (i) (hi : i ∈ f.support) : a i ≠ 0 :=
      (map_ne_zero (algebraMap (alg k) Germ)).mpr (MvPolynomial.mem_support_iff.mp hi)
    let u (i : Fin 2 →₀ ℕ) := a i*(x^(i 0)*p^(i 1))
    have hu' : ∀ i : Fin 2 →₀ ℕ, (∏ j, z j ^ i j) = x^(i 0)*p^(i 1) := by
      intro i
      simp [Fin.prod_univ_two,z]
    simp only [hu'] at he
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image f.support (fun i => V.valuation (u i))
      (MvPolynomial.support_nonempty.mpr hn)
    have hi₀ : u i ≠ 0 := mul_ne_zero (ha' i hi)
      (mul_ne_zero (pow_ne_zero _ v.x_ne) (pow_ne_zero _ hp))
    refine tied_rate (u := u) hi hm hi₀ (fun c => (v.const c).le) Res.one
      (fun j => (h.horiz v (ha j)).add
        (((Res.const (j 0 : ℂ)).mul hl).add ((Res.const (j 1 : ℂ)).mul hu)))
      (fun j => term _ _ (a j) _ _ hx hp' _ _) ?_
      (c := fun _ => 1) one_ne_zero ?_
    · intro j hj hne hval hh
      simp only [mul_zero,zero_add,mul_one] at hh
      have h1 : j 1 = i 1 := by exact_mod_cast hh
      simp only [u,map_mul,map_pow,v.base_unit _ (ha j) (ha' j hj),
        v.base_unit _ (ha i) (ha' i hi),one_mul,h1] at hval
      have h0 := (pow_right_strictMono₀ v.large).injective
        (mul_right_cancel₀ (pow_ne_zero _ ((V.valuation.pos_iff.mpr hp).ne')) hval)
      exact hne (Finsupp.ext fun l => by fin_cases l <;> assumption)
    · simpa only [u,a,map_one,one_mul] using he
  have he := hai.transcendental_adjoin (show (1 : Fin 2) ∉ ({0} : Set (Fin 2)) by simp)
  rw [Set.image_singleton, ← IntermediateField.transcendental_adjoin_iff] at he
  exact he

end

end QS.ParticularAlg.Signed
