module

public import QS.Proofs.SliceDriftState
public import QS.Proofs.MomentFieldDegree
import Mathlib.Tactic.ComputeDegree
import QS.Proofs.MomentFieldValuation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic dimension of the drifting state

Compare `MomentFieldDimension` and `MomentFieldDegree`. The extra
`r R_m D_*²` in the eliminant has degree at most two in h. The coefficient
of ∂ₘ in the chain rule is still in the coefficient field, so the same
valuation lemma excludes three independent coordinates.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.MomentField QS.PeriodicMoment Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}

/-- The elimination polynomial `elimP` with the unit drift correction. -/
theorem DriftState.eval_elimP [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    (elimP (algebraMap ℝ K E) (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc)
      (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
      (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m +
      C ((x ^ 2 + y ^ 2) * rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁)
        (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) *
          dStarP (algebraMap ℝ K E) (algebraMap ℝ K lam) x y ^ 2).eval h = 0 := by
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

/-- `h` is algebraic over `ℝ(i, w, p, m)`, `p = x + iy`. Eliminating `h'` from
`eq4` and `eqStar` gives the corrected `elimP`, a polynomial in `h` of degree five with leading
coefficient `r⁴ y ≠ 0` and coefficients in `ℝ(i, w, p)[m]` (`x = (p + r/p)/2`,
`y = (p - r/p)/(2i)`). -/
theorem DriftState.isAlgebraic_h [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hI : I ^ 2 = -1)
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

  obtain ⟨hxF, hyF⟩ := xy_mem_of hI hr hIF hPF hrF
  refine isAlgebraic_of_mem_lifts (p := elimP (algebraMap ℝ K E) (algebraMap ℝ K g)
    (algebraMap ℝ K lam) (algebraMap ℝ K Cc) (algebraMap ℝ K α) (algebraMap ℝ K β)
    (algebraMap ℝ K p₀) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m +
      C ((x ^ 2 + y ^ 2) * rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁)
        (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) *
          dStarP (algebraMap ℝ K E) (algebraMap ℝ K lam) x y ^ 2)
    ?_ ?_ hs.eval_elimP
  · rw [lifts_iff_liftsRing]
    refine add_mem ((lifts_iff_liftsRing _ _).mp (elimP_mem_lifts (hcF _) (hcF _) (hcF _)
      (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) (hcF _) hwF hxF hyF hmF)) ?_
    have hCm : ∀ c ∈ F, C c ∈ liftsRing (algebraMap F K) := fun c hc =>
      (lifts_iff_liftsRing (algebraMap F K) _).mp
        (by simpa using C_mem_lifts (algebraMap F K) ⟨c, hc⟩)
    have hXm : (X : K[X]) ∈ liftsRing (algebraMap F K) :=
      (lifts_iff_liftsRing (algebraMap F K) _).mp (X_mem_lifts _)
    have hRm := rForceM_mem (hcF α) (hcF p₁) (hcF p₂) (hcF p₃) hwF hmF
    unfold dStarP
    exact mul_mem (hCm _ (mul_mem hrF hRm)) (pow_mem (add_mem (mul_mem (hCm _ hrF) hXm)
      (hCm _ (add_mem (mul_mem (hcF _) hyF)
        (div_mem (mul_mem (hcF _) hrF) (ofNat_mem F 2))))) 2)
  · intro h0
    have h5 := congrArg (fun p : K[X] => p.coeff 5) h0
    have hdeg : ∀ a b c d e : K, (C a * dStarP b c d e ^ 2).natDegree < 5 := by
      intros
      unfold dStarP
      compute_degree
      norm_num
    rw [coeff_add, coeff_eq_zero_of_natDegree_lt (hdeg ..), add_zero, coeff_zero] at h5
    have := coeff_elimP_five (algebraMap ℝ K E) (algebraMap ℝ K g) (algebraMap ℝ K lam)
      (algebraMap ℝ K Cc) (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w x y m
    rw [h5] at this
    exact mul_ne_zero (pow_ne_zero 4 hr) hy this.symm

/-- With a nonconstant forcing polynomial the elements `w`, `p = x + iy` and `m` are
algebraically dependent over `ℝ` (equivalently over `ℂ = ℝ(i)`). Use the weights `2n, 5`
for `h, m` in `elimP` at a place over `m = ∞` (`exists_puiseux_order`), and the order argument
`false_of_mixedOrder` (`deg h = 2n/5` and `V B/B = -x/(5y)` for `V = ip∂_p`, against
`deg h' ≤ max(b, n - b)`). -/
theorem DriftState.not_algebraicIndependent_wpm [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) :
    ¬AlgebraicIndependent ℝ ![w, x + I * y, m] := by
  intro hind
  obtain ⟨ord, ds, dt, dz, ho, hk, hmo, hcd, hch, hpart⟩ :=
    exists_puiseux_order hC.deriv hC.I_sq hC.deriv_I hind (hs.isAlgebraic_h hC.I_sq hy hr)
  have hD := hC.deriv
  have hI := hC.I_sq
  have hdt := hcd.derivT
  set k := IntermediateField.adjoin ℝ ({I, w, x + I * y} : Set K) with hk_def
  set F := IntermediateField.adjoin ℝ ({I, w, x + I * y, m, h} : Set K) with hF_def
  have hkF : k ≤ F := IntermediateField.adjoin.mono ℝ _ _ (by
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
    tauto)
  have hIk : I ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwk : w ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hPk : x + I * y ∈ k := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : m ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hhF : h ∈ F := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hck : ∀ c : ℝ, algebraMap ℝ K c ∈ k := fun c => IntermediateField.algebraMap_mem k c
  have hrk : x ^ 2 + y ^ 2 ∈ k := by
    rw [hs.sys.energy]
    exact sub_mem (hck E) (mul_mem hwk (hck _))
  obtain ⟨hxk, hyk⟩ := xy_mem_of hI hr hIk hPk hrk
  have hIF := hkF hIk
  have hPF := hkF hPk
  have hyF := hkF hyk
  have hrF := hkF hrk
  have hk0 : ∀ c ∈ k, OrdGe ord c 0 := fun c hc => ordGe_of_mem hk hc
  -- transcendence of `m` and `w`
  have hm0 : m ≠ 0 := by simpa using hind.ne_zero 2
  have hwR : ∀ c : ℝ, w ≠ algebraMap ℝ K c := by
    intro c hc
    apply hind.transcendental 0
    simp only [Matrix.cons_val_zero]
    rw [hc]
    exact isAlgebraic_algebraMap c
  -- the forcing orders
  have hcase : algebraMap ℝ K p₃ ≠ 0 ∨ (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ ≠ 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ = 0 ∧
        3 * algebraMap ℝ K p₁ * w - algebraMap ℝ K α ≠ 0) := by
    by_cases h3 : p₃ = 0
    · by_cases h2 : p₂ = 0
      · have h1 : p₁ ≠ 0 := fun h1 => hp ⟨h1, h2, h3⟩
        refine Or.inr (Or.inr ⟨by rw [h3, map_zero], by rw [h2, map_zero],
          fun h0 => hwR (α / (3 * p₁)) ?_⟩)
        have hc1 : algebraMap ℝ K p₁ ≠ 0 := (_root_.map_ne_zero _).mpr h1
        rw [map_div₀, map_mul, map_ofNat]
        field_simp
        linear_combination h0
      · exact Or.inr (Or.inl ⟨by rw [h3, map_zero], (_root_.map_ne_zero _).mpr h2⟩)
    · exact Or.inl ((_root_.map_ne_zero _).mpr h3)
  obtain ⟨n, hn1, hn3, hR0, hRo, hRW, hRM, hΦ⟩ := forcing_orders_of ho hk hm0 hmo hwk hs.w_ne
    (hck α) (hck β) (hck p₀) (hck p₁) (hck p₂) (hck p₃) (by norm_num) (by norm_num) hcase
  -- memberships of the coefficients
  have hδk : algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2 ∈ k :=
    add_mem (mul_mem (hck E) hyk) (div_mem (mul_mem (hck lam) hrk) (ofNat_mem k 2))
  have hawk : 2 * w * x ∈ k := mul_mem (mul_mem (ofNat_mem k 2) hwk) hxk
  have hamk : 1 + 2 * y * w⁻¹ ∈ k :=
    add_mem (one_mem k) (mul_mem (mul_mem (ofNat_mem k 2) hyk) (inv_mem hwk))
  have hIPk : I * (x + I * y) ∈ k := mul_mem hIk hPk
  have hc0k : 2 * y ^ 2 - w * algebraMap ℝ K 4⁻¹ - 2 * I * x * y ∈ k :=
    sub_mem (sub_mem (mul_mem (ofNat_mem k 2) (pow_mem hyk 2)) (mul_mem hwk (hck _)))
      (mul_mem (mul_mem (mul_mem (ofNat_mem k 2) hIk) hxk) hyk)
  have hRD : OrdGe ord (rForceW (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
      (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m * (2 * w * x) +
      rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
        (algebraMap ℝ K p₃) w m * (1 + 2 * y * w⁻¹)) (-n) :=
    ho.ge_add ((ho.ge_mul hRW (hk0 _ hawk)).mono (by linarith))
      ((ho.ge_mul hRM (hk0 _ hamk)).mono (by linarith))
  -- `eq4` and `eqStar`
  have h4 : ((x ^ 2 + y ^ 2) * h +
      (algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2)) * D h =
      (x ^ 2 + y ^ 2) * x * h ^ 2 + aOne (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h +
        aZero (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y -
        rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
        (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m := by
    have e := hs.eq4
    simp only [dStar, lForce] at e
    linear_combination e
  have hstar : (x ^ 2 + y ^ 2) ^ 2 * D h ^ 2 + (x ^ 2 + y ^ 2) ^ 2 * y * h ^ 3 =
      psiQ2 (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h ^ 2 +
        psiQ1 (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y * h +
        psiQ0 (algebraMap ℝ K g) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y +
        (psiS1 (algebraMap ℝ K E) x y * h +
          psiS0 (algebraMap ℝ K E) (algebraMap ℝ K lam) (algebraMap ℝ K Cc) w x y) * D h -
        (x ^ 2 + y ^ 2) * (rForceW (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀)
          (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m * (2 * w * x) +
          rForceM (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂)
            (algebraMap ℝ K p₃) w m * (1 + 2 * y * w⁻¹)) -
        ((x ^ 2 + y ^ 2) * h + (algebraMap ℝ K E * y + algebraMap ℝ K lam * (x ^ 2 + y ^ 2) / 2)) *
          phiForce (algebraMap ℝ K α) (algebraMap ℝ K p₁) (algebraMap ℝ K p₂) (algebraMap ℝ K p₃)
            w m := by
    have e := hs.eqStar
    simp only [psi, dStar] at e
    linear_combination e
  -- the chain rule
  have hDP : D (x + I * y) = I * (x + I * y) * h + (2 * y ^ 2 - w * algebraMap ℝ K 4⁻¹ -
      2 * I * x * y) := by
    rw [hD.add, hD.mul, hs.x_deriv, hs.y_deriv, hC.deriv_I]
    linear_combination (-y * h) * hI
  have hchain : D h = 2 * w * x * ds h + (I * (x + I * y) * h + (2 * y ^ 2 -
      w * algebraMap ℝ K 4⁻¹ - 2 * I * x * y)) * dt h + (1 + 2 * y * w⁻¹) * dz h := by
    rw [hch h hhF, hs.sys.w_deriv, hDP, hs.sys.m_deriv]
  -- `∂_t` kills `ℝ(w, m)`
  have hAF : IntermediateField.adjoin ℝ ({w, m} : Set K) ≤ F :=
    IntermediateField.adjoin.mono ℝ _ _ (by
      intro a ha
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha ⊢
      tauto)
  have hkill : ∀ f ∈ IntermediateField.adjoin ℝ ({w, m} : Set K), dt f = 0 := by
    intro f hf
    refine hdt.eq_zero_of_mem_adjoin hAF ?_ hf
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha | ha
    · rw [ha]
      exact hcd.dt_s
    · rw [ha]
      exact hcd.dt_z
  have hwA : w ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmA : m ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcA : ∀ c : ℝ, algebraMap ℝ K c ∈ IntermediateField.adjoin ℝ ({w, m} : Set K) :=
    fun c => IntermediateField.algebraMap_mem _ c
  have hdtr : dt (x ^ 2 + y ^ 2) = 0 := hkill _ (by
    rw [hs.sys.energy]
    exact sub_mem (hcA E) (mul_mem hwA (hcA _)))
  have hRA := rForce_mem (hcA α) (hcA β) (hcA p₀) (hcA p₁) (hcA p₂) (hcA p₃) hwA hmA
  have hdtR := hkill _ hRA
  have hRF := hAF hRA
  -- `∂_t y · (i p) = x`
  have e1 : y * (2 * I * (x + I * y)) = (x + I * y) ^ 2 - (x ^ 2 + y ^ 2) := by
    linear_combination y ^ 2 * hI
  have e2 := congrArg dt e1
  rw [hdt.mul _ hyF _ (mul_mem (mul_mem (ofNat_mem F 2) hIF) hPF),
    hdt.mul _ (mul_mem (ofNat_mem F 2) hIF) _ hPF, hdt.mul _ (ofNat_mem F 2) _ hIF, hdt.ofNat 2,
    hcd.dt_I, hcd.dt_t, hdt.sub (pow_mem hPF 2) hrF, hdt.sq hPF, hcd.dt_t, hdtr] at e2
  have hdty : dt y * (I * (x + I * y)) = x := by linear_combination e2 / 2
  have hIP0 : I * (x + I * y) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdty
    exact hx hdty.symm
  have hdty0 : dt y ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdty
    exact hx hdty.symm
  have hdtyo : ord (dt y) = 0 := by
    have e := ho.mul _ _ hdty0 hIP0
    rw [hdty, hk _ hxk hx, hk _ hIPk hIP0] at e
    linarith
  -- `∂_t N` for `N = y r² h⁵ + R²`
  have hNF : y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2 ∈ F :=
    add_mem (mul_mem (mul_mem hyF (pow_mem hrF 2)) (pow_mem hhF 5)) (pow_mem hRF 2)
  have hdtN : ∀ q, OrdGe ord (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2) q →
      OrdGe ord (dt (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2)) q := by
    intro q hq
    by_cases hN0 : y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2 = 0
    · rw [hN0, hdt.zero]
      exact OrdGe.zero q
    · rcases hq with hq | hq
      · exact absurd hq hN0
      · exact (hpart _ hNF hN0).2.1.mono hq
  have hdtNe : dt (y * (x ^ 2 + y ^ 2) ^ 2 * h ^ 5 +
        (rForce (algebraMap ℝ K α) (algebraMap ℝ K β) (algebraMap ℝ K p₀) (algebraMap ℝ K p₁)
          (algebraMap ℝ K p₂) (algebraMap ℝ K p₃) w m) ^ 2) =
      (x ^ 2 + y ^ 2) ^ 2 * h ^ 4 * (dt y * h + 5 * y * dt h) := by
    have hp5 := hdt.pow hhF 4
    norm_num at hp5
    rw [hdt.add _ (mul_mem (mul_mem hyF (pow_mem hrF 2)) (pow_mem hhF 5)) _ (pow_mem hRF 2),
      hdt.mul _ (mul_mem hyF (pow_mem hrF 2)) _ (pow_mem hhF 5), hdt.mul _ hyF _ (pow_mem hrF 2),
      hdt.sq hrF, hdtr, hdt.sq hRF, hdtR, hp5]
    ring
  exact false_of_mixedOrder ho hn1 hn3 hr (hk _ hrk hr) (hk0 _ hxk) hy (hk _ hyk hy) (hk0 _ hδk)
    (hk0 _ (aOne_mem (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (aZero_mem (hck _) (hck _) (hck _) hwk hxk hyk)) hR0 hRo hRD hΦ
    (hk0 _ (psiQ2_mem (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiQ1_mem (hck _) (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiQ0_mem (hck _) (hck _) (hck _) hwk hxk hyk))
    (hk0 _ (psiS1_mem (hck _) hxk hyk))
    (hk0 _ (psiS0_mem (hck _) (hck _) (hck _) hwk hxk hyk)) h4 hstar hchain
    (hk0 _ hawk) (hk0 _ hamk) (hk0 _ hc0k) hIP0 (hk _ hIPk hIP0) (fun hh0 => hpart h hhF hh0)
    (fun hh0 => by rw [hh0]; exact hD.zero) hdty0 hdtyo (hk0 _ (ofNat_mem k 2))
    (hk 5 (ofNat_mem k 5) (by norm_num)) hdtN hdtNe


end QS.SliceDrift
