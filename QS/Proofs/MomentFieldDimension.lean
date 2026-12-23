module

public import QS.Proofs.MomentFieldState
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The algebraic dimension of a mixed arc

In a field `K` with a derivation whose constants are `ℝ + ℝi` (`IsComplexConstants`), take the
state of a mixed arc (`IsMixedArcState`) with `x, y, r ≠ 0` and put `p = x + iy`.

* `IsMixedArcState.isAlgebraic_h`: `h` is algebraic over `ℝ(i, w, p, m)` (the `h⁵` coefficient
  `r⁴y` of the elimination polynomial is nonzero);
* `IsMixedArcState.not_algebraicIndependent_wpm`: with a nonconstant forcing polynomial,
  `w, p, m` are algebraically dependent, so the state has transcendence degree at most two.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

open Polynomial

section Elim

variable {K : Type*} [Field K]

/-- `D_* = r h + E y + λ r/2` as a polynomial in `h`. -/
noncomputable def dStarP (cE cl x y : K) : K[X] :=
  C (x ^ 2 + y ^ 2) * X + C (cE * y + cl * (x ^ 2 + y ^ 2) / 2)

/-- `L = r x h² + A₁ h + A₀ - R` as a polynomial in `h`. -/
noncomputable def lForceP (cg cl cC ca cb c0 c1 c2 c3 w x y m : K) : K[X] :=
  C ((x ^ 2 + y ^ 2) * x) * X ^ 2 + C (aOne cl cC w x y) * X +
    C (aZero cg cl cC w x y - rForce ca cb c0 c1 c2 c3 w m)

/-- The part of `Ψ` free of `h'`, as a polynomial in `h` (degree two). -/
noncomputable def psi0P (cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K) : K[X] :=
  C (psiQ2 cl cC w x y) * X ^ 2 + C (psiQ1 cg cl cC w x y) * X +
    C (psiQ0 cg cl cC w x y - (x ^ 2 + y ^ 2) * (rForceW ca cb c0 c1 c2 c3 w m * (2 * w * x) +
      rForceM ca c1 c2 c3 w m * (2 * y * w⁻¹))) -
    dStarP cE cl x y * C (phiForce ca c1 c2 c3 w m)

/-- The coefficient of `h'` in `Ψ`, as a polynomial in `h` (degree one). -/
noncomputable def psi1P (cE cl cC w x y : K) : K[X] :=
  C (psiS1 cE x y) * X + C (psiS0 cE cl cC w x y)

/-- The part of degree at most four of the elimination polynomial `elimP`. -/
noncomputable def elimLowP (cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K) : K[X] :=
  C ((x ^ 2 + y ^ 2) ^ 2) * lForceP cg cl cC ca cb c0 c1 c2 c3 w x y m ^ 2 +
    C ((x ^ 2 + y ^ 2) ^ 2 * y) * X ^ 3 *
      (C (2 * (x ^ 2 + y ^ 2) * (cE * y + cl * (x ^ 2 + y ^ 2) / 2)) * X +
        C ((cE * y + cl * (x ^ 2 + y ^ 2) / 2) ^ 2)) -
    psi0P cE cg cl cC ca cb c0 c1 c2 c3 w x y m * dStarP cE cl x y ^ 2 -
    psi1P cE cl cC w x y * dStarP cE cl x y * lForceP cg cl cC ca cb c0 c1 c2 c3 w x y m

/-- The elimination identity as a polynomial in `h`: `r² L² + r² y h³ D_*² - Ψ₀ D_*² - Ψ₁ D_* L`,
with leading term `r⁴ y X⁵`. -/
noncomputable def elimP (cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K) : K[X] :=
  C ((x ^ 2 + y ^ 2) ^ 4 * y) * X ^ 5 + elimLowP cE cg cl cC ca cb c0 c1 c2 c3 w x y m

theorem natDegree_elimLowP (cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K) :
    (elimLowP cE cg cl cC ca cb c0 c1 c2 c3 w x y m).natDegree ≤ 4 := by
  unfold elimLowP lForceP psi0P psi1P dStarP
  compute_degree

theorem coeff_elimP_five (cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K) :
    (elimP cE cg cl cC ca cb c0 c1 c2 c3 w x y m).coeff 5 = (x ^ 2 + y ^ 2) ^ 4 * y := by
  rw [elimP, coeff_add, coeff_C_mul_X_pow,
    coeff_eq_zero_of_natDegree_lt ((natDegree_elimLowP ..).trans_lt (by norm_num)), add_zero]
  simp

end Elim

section Mem

variable {K : Type*} [Field K] [Algebra ℝ K] {F : IntermediateField ℝ K}

theorem aOne_mem {cl cC w x y : K} (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F) (hx : x ∈ F)
    (hy : y ∈ F) : aOne cl cC w x y ∈ F := by
  unfold aOne
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem aZero_mem {cg cl cC w x y : K} (h0 : cg ∈ F) (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F)
    (hx : x ∈ F) (hy : y ∈ F) : aZero cg cl cC w x y ∈ F := by
  unfold aZero
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem rForce_mem {ca cb c0 c1 c2 c3 w m : K} (ha : ca ∈ F) (hb : cb ∈ F) (h0 : c0 ∈ F)
    (h1 : c1 ∈ F) (h2 : c2 ∈ F) (h3 : c3 ∈ F) (hw : w ∈ F) (hm : m ∈ F) :
    rForce ca cb c0 c1 c2 c3 w m ∈ F := by
  unfold rForce
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem rForceW_mem {ca cb c0 c1 c2 c3 w m : K} (ha : ca ∈ F) (hb : cb ∈ F) (h0 : c0 ∈ F)
    (h1 : c1 ∈ F) (h2 : c2 ∈ F) (h3 : c3 ∈ F) (hw : w ∈ F) (hm : m ∈ F) :
    rForceW ca cb c0 c1 c2 c3 w m ∈ F := by
  unfold rForceW
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem rForceM_mem {ca c1 c2 c3 w m : K} (ha : ca ∈ F) (h1 : c1 ∈ F) (h2 : c2 ∈ F)
    (h3 : c3 ∈ F) (hw : w ∈ F) (hm : m ∈ F) : rForceM ca c1 c2 c3 w m ∈ F := by
  unfold rForceM
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem phiForce_mem {ca c1 c2 c3 w m : K} (ha : ca ∈ F) (h1 : c1 ∈ F) (h2 : c2 ∈ F)
    (h3 : c3 ∈ F) (hw : w ∈ F) (hm : m ∈ F) : phiForce ca c1 c2 c3 w m ∈ F := by
  unfold phiForce
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem psiQ2_mem {cl cC w x y : K} (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F) (hx : x ∈ F)
    (hy : y ∈ F) : psiQ2 cl cC w x y ∈ F := by
  unfold psiQ2
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem psiQ1_mem {cg cl cC w x y : K} (h0 : cg ∈ F) (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F)
    (hx : x ∈ F) (hy : y ∈ F) : psiQ1 cg cl cC w x y ∈ F := by
  unfold psiQ1
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem psiQ0_mem {cg cl cC w x y : K} (h0 : cg ∈ F) (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F)
    (hx : x ∈ F) (hy : y ∈ F) : psiQ0 cg cl cC w x y ∈ F := by
  unfold psiQ0
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem psiS1_mem {cE x y : K} (h0 : cE ∈ F) (hx : x ∈ F) (hy : y ∈ F) : psiS1 cE x y ∈ F := by
  unfold psiS1
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

theorem psiS0_mem {cE cl cC w x y : K} (h0 : cE ∈ F) (h1 : cl ∈ F) (h2 : cC ∈ F) (hw : w ∈ F)
    (hx : x ∈ F) (hy : y ∈ F) : psiS0 cE cl cC w x y ∈ F := by
  unfold psiS0
  apply_rules (maxDepth := 2000) [ofNat_mem, one_mem, add_mem, sub_mem, mul_mem, pow_mem, div_mem,
    inv_mem, neg_mem]

/-- The elimination polynomial has its coefficients in any intermediate field containing
`w, x, y, m` (and the real constants). -/
theorem elimP_mem_lifts {cE cg cl cC ca cb c0 c1 c2 c3 w x y m : K} (hE : cE ∈ F) (hg : cg ∈ F)
    (hl : cl ∈ F) (hC : cC ∈ F) (ha : ca ∈ F) (hb : cb ∈ F) (h0 : c0 ∈ F) (h1 : c1 ∈ F)
    (h2 : c2 ∈ F) (h3 : c3 ∈ F) (hw : w ∈ F) (hx : x ∈ F) (hy : y ∈ F) (hm : m ∈ F) :
    elimP cE cg cl cC ca cb c0 c1 c2 c3 w x y m ∈ lifts (algebraMap F K) := by
  have hCm : ∀ c ∈ F, C c ∈ liftsRing (algebraMap F K) := fun c hc =>
    (lifts_iff_liftsRing (algebraMap F K) _).mp
      (by simpa using C_mem_lifts (algebraMap F K) ⟨c, hc⟩)
  have hXm : (X : K[X]) ∈ liftsRing (algebraMap F K) :=
    (lifts_iff_liftsRing (algebraMap F K) _).mp (X_mem_lifts _)
  have hA1 := aOne_mem hl hC hw hx hy
  have hA0 := aZero_mem hg hl hC hw hx hy
  have hR := rForce_mem ha hb h0 h1 h2 h3 hw hm
  have hRw := rForceW_mem ha hb h0 h1 h2 h3 hw hm
  have hRm := rForceM_mem ha h1 h2 h3 hw hm
  have hPh := phiForce_mem ha h1 h2 h3 hw hm
  have hQ2 := psiQ2_mem hl hC hw hx hy
  have hQ1 := psiQ1_mem hg hl hC hw hx hy
  have hQ0 := psiQ0_mem hg hl hC hw hx hy
  have hS1 := psiS1_mem hE hx hy
  have hS0 := psiS0_mem hE hl hC hw hx hy
  have hr : x ^ 2 + y ^ 2 ∈ F := add_mem (pow_mem hx 2) (pow_mem hy 2)
  have hd : cE * y + cl * (x ^ 2 + y ^ 2) / 2 ∈ F :=
    add_mem (mul_mem hE hy) (div_mem (mul_mem hl hr) (ofNat_mem F 2))
  have hDs : dStarP cE cl x y ∈ liftsRing (algebraMap F K) := by
    unfold dStarP
    exact add_mem (mul_mem (hCm _ hr) hXm) (hCm _ hd)
  have hL : lForceP cg cl cC ca cb c0 c1 c2 c3 w x y m ∈ liftsRing (algebraMap F K) := by
    unfold lForceP
    exact add_mem (add_mem (mul_mem (hCm _ (mul_mem hr hx)) (pow_mem hXm 2))
      (mul_mem (hCm _ hA1) hXm)) (hCm _ (sub_mem hA0 hR))
  have hP0 : psi0P cE cg cl cC ca cb c0 c1 c2 c3 w x y m ∈ liftsRing (algebraMap F K) := by
    unfold psi0P
    exact sub_mem (add_mem (add_mem (mul_mem (hCm _ hQ2) (pow_mem hXm 2)) (mul_mem (hCm _ hQ1) hXm))
      (hCm _ (sub_mem hQ0 (mul_mem hr (add_mem
        (mul_mem hRw (mul_mem (mul_mem (ofNat_mem F 2) hw) hx))
        (mul_mem hRm (mul_mem (mul_mem (ofNat_mem F 2) hy) (inv_mem hw))))))))
      (mul_mem hDs (hCm _ hPh))
  have hP1 : psi1P cE cl cC w x y ∈ liftsRing (algebraMap F K) := by
    unfold psi1P
    exact add_mem (mul_mem (hCm _ hS1) hXm) (hCm _ hS0)
  rw [lifts_iff_liftsRing]
  unfold elimP elimLowP
  exact add_mem (mul_mem (hCm _ (mul_mem (pow_mem hr 4) hy)) (pow_mem hXm 5))
    (sub_mem (sub_mem (add_mem (mul_mem (hCm _ (pow_mem hr 2)) (pow_mem hL 2))
      (mul_mem (mul_mem (hCm _ (mul_mem (pow_mem hr 2) hy)) (pow_mem hXm 3))
        (add_mem (mul_mem (hCm _ (mul_mem (mul_mem (ofNat_mem F 2) hr) hd)) hXm)
          (hCm _ (pow_mem hd 2)))))
      (mul_mem hP0 (pow_mem hDs 2))) (mul_mem (mul_mem hP1 hDs) hL))

end Mem

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- `h` is a root of the elimination polynomial. -/
theorem IsMixedArcState.eval_elimP [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    (elimP (algebraMap ℝ K E) (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc)
      (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
      (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m).eval h = 0 := by
  have e4 := hs.eq4
  have eS := hs.eqStar
  set cE := algebraMap ℝ K E
  set cg := algebraMap ℝ K g
  set cl := algebraMap ℝ K lam
  set cC := algebraMap ℝ K Cc
  set ca := algebraMap ℝ K α
  set cb := algebraMap ℝ K β
  set c0 := algebraMap ℝ K p₀
  set c1 := algebraMap ℝ K p₁
  set c2 := algebraMap ℝ K p₂
  set c3 := algebraMap ℝ K p₃
  have eD : (dStarP cE cl x y).eval h = dStar cE cl x y h := by
    simp only [dStarP, dStar, eval_add, eval_mul, eval_C, eval_X]
    ring
  have eL : (lForceP cg cl cC ca cb c0 c1 c2 c3 w x y m).eval h =
      lForce cg cl cC ca cb c0 c1 c2 c3 w x y m h := by
    simp only [lForceP, lForce, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    ring
  have eP : psi cE cg cl cC ca cb c0 c1 c2 c3 w x y m h (D h) =
      (psi0P cE cg cl cC ca cb c0 c1 c2 c3 w x y m).eval h +
        (psi1P cE cl cC w x y).eval h * D h := by
    simp only [psi, psi0P, psi1P, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eD]
    ring
  rw [eP] at eS
  simp only [elimP, elimLowP, eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eD, eL]
  set L := lForce cg cl cC ca cb c0 c1 c2 c3 w x y m h
  set P1 := (psi1P cE cl cC w x y).eval h
  simp only [dStar] at e4 ⊢
  linear_combination ((x ^ 2 + y ^ 2) * h + cE * y + cl * (x ^ 2 + y ^ 2) / 2) ^ 2 * eS -
    ((x ^ 2 + y ^ 2) ^ 2 * (L + ((x ^ 2 + y ^ 2) * h + cE * y + cl * (x ^ 2 + y ^ 2) / 2) * D h) -
      P1 * ((x ^ 2 + y ^ 2) * h + cE * y + cl * (x ^ 2 + y ^ 2) / 2)) * e4

/-- A root of a nonzero polynomial whose coefficients lie in an intermediate field is algebraic
over it. -/
theorem isAlgebraic_of_mem_lifts {F : IntermediateField ℝ K} {a : K} {p : K[X]}
    (hp : p ∈ lifts (algebraMap F K)) (hp0 : p ≠ 0) (ha : p.eval a = 0) : IsAlgebraic F a := by
  rw [lifts_iff_set_range] at hp
  obtain ⟨q, rfl⟩ := hp
  refine ⟨q, fun h0 => hp0 (by rw [h0, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_eq_eval_map]
  exact ha

/-- `h` is algebraic over `ℝ(i, w, p, m)`, `p = x + iy`. Eliminating `h'` from
`eq4` and `eqStar` gives `elimP`, a polynomial in `h` of degree five with leading
coefficient `r⁴ y ≠ 0` and coefficients in `ℝ(i, w, p)[m]` (`x = (p + r/p)/2`,
`y = (p - r/p)/(2i)`). -/
theorem IsMixedArcState.isAlgebraic_h [hK : CharZero K]
    (hs : IsMixedArcState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hI : I ^ 2 = -1)
    (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0) :
    IsAlgebraic (IntermediateField.adjoin ℝ {I, w, x + I * y, m}) h := by
  set F := IntermediateField.adjoin ℝ ({I, w, x + I * y, m} : Set K)
  have hIF : I ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwF : w ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hPF : x + I * y ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcF : ∀ c : ℝ, algebraMap ℝ K c ∈ F := fun c => IntermediateField.algebraMap_mem F c
  have hrF : x ^ 2 + y ^ 2 ∈ F := by
    rw [hs.sys.energy]
    exact sub_mem (hcF E) (mul_mem hwF (hcF _))
  have hPP : (x + I * y) * (x - I * y) = x ^ 2 + y ^ 2 := by linear_combination (-y ^ 2) * hI
  have hP0 : x + I * y ≠ 0 := fun h0 => hr (by rw [← hPP, h0, zero_mul])
  have hI0 : I ≠ 0 := fun h0 => by
    rw [h0] at hI
    norm_num at hI
  have hQ : (x ^ 2 + y ^ 2) * (x + I * y)⁻¹ = x - I * y := by
    rw [← hPP]
    field_simp
  have hxF : x ∈ F := by
    have e : x = ((x + I * y) + (x ^ 2 + y ^ 2) * (x + I * y)⁻¹) / 2 := by
      rw [hQ]
      ring
    rw [e]
    exact div_mem (add_mem hPF (mul_mem hrF (inv_mem hPF))) (ofNat_mem F 2)
  have hyF : y ∈ F := by
    have e : y = ((x + I * y) - (x ^ 2 + y ^ 2) * (x + I * y)⁻¹) / (2 * I) := by
      rw [hQ]
      field_simp
      ring
    rw [e]
    exact div_mem (sub_mem hPF (mul_mem hrF (inv_mem hPF))) (mul_mem (ofNat_mem F 2) hIF)
  refine isAlgebraic_of_mem_lifts (p := elimP (algebraMap ℝ K E) (algebraMap ℝ K g)
    (algebraMap ℝ K lam) (algebraMap ℝ K Cc) (algebraMap ℝ K α) (algebraMap ℝ K β)
    (algebraMap ℝ K p₀) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m)
    ?_ ?_ hs.eval_elimP
  · exact elimP_mem_lifts (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _)
      (hcF _) hwF hxF hyF hmF
  · intro h0
    have := coeff_elimP_five (algebraMap ℝ K E) (algebraMap ℝ K g) (algebraMap ℝ K lam)
      (algebraMap ℝ K Cc) (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m
    rw [h0, coeff_zero] at this
    exact mul_ne_zero (pow_ne_zero 4 hr) hy this.symm

end QS.PeriodicMoment
