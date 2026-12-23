module

public import QS.Proofs.SliceDriftRegular
public import QS.Proofs.SliceDriftField
public import QS.Proofs.MomentFieldHigherPole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# No pole of the first moment

At a pole of both w and the time differential the unit drift simplifies the exclusion. A bound
on Ξ/w forces m bounded. Then its derivative has positive order, contradicting the unit
leading term. This covers both simple and higher poles, without a leading coefficient
calculation for Ξ. The cubic bound and final place argument are as in `MomentFieldPoles`.
-/

@[expose] public section

namespace QS.SliceDrift

open QS.MomentField QS.PeriodicMoment

variable {K : Type*} [Field K] [Algebra ℝ K] {D : K → K} {I : K}
  {E g lam Cc α β p₀ p₁ p₂ p₃ : ℝ} {w x y m h : K}
  {ord : K → ℚ} {L : IntermediateField ℝ K} {u : K} {θ σ : ℚ}

/-- The rows give `Ξ/w = P(m) + ν²(p₂ + p₃m) - ν(β + αm)`. -/
theorem DriftState.xi_eq_cubic
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) :
    (D (fG D E g lam w x y * w⁻¹) - algebraMap ℝ K Cc * D y - (D m - 1) * D (fS D E x y)) * w⁻¹ =
      algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m + 3 * algebraMap ℝ K p₂ * m ^ 2 +
        algebraMap ℝ K p₃ * m ^ 3 + w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m) -
        w⁻¹ * (algebraMap ℝ K β + algebraMap ℝ K α * m) := by
  have hD := hs.deriv
  have hν : w * w⁻¹ = 1 := mul_inv_cancel₀ hs.w_ne
  have hT : D (fT D E g lam Cc w x y m) = D (fG D E g lam w x y * w⁻¹) -
      algebraMap ℝ K Cc * D y - (D m * D (fS D E x y) + m * D (D (fS D E x y))) := by
    unfold fT
    rw [hD.sub, hD.sub, hD.const_mul, hD.mul m]
  have e := hs.sys.second
  rw [hT] at e
  linear_combination w⁻¹ * e + (w⁻¹ * m) * hs.sys.first +
    (algebraMap ℝ K p₀ + 3 * algebraMap ℝ K p₁ * m + 3 * algebraMap ℝ K p₂ * m ^ 2 +
      algebraMap ℝ K p₃ * m ^ 3 + w⁻¹ ^ 2 * (algebraMap ℝ K p₂ + algebraMap ℝ K p₃ * m)) * hν

section
variable [CharZero K]

/-- When time has a pole, differentiation does not worsen orders. At a
pole of w of order a < 0, use orders ≥ a/2 for y, ≥ 3a/2 for S, and
≥ 2a for G. The first quantity returned controls m' - 1. -/
theorem DriftState.bounded_xi (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h)
    (hx : x ≠ 0) (hy : y ≠ 0) (hd : PoleData D I ord L u θ σ w x y m h)
    (hθ : θ ≤ 0) (ha : ord w < 0) :
    OrdGe ord (2 * y * w⁻¹) (-ord w / 2) ∧
    OrdGe ord ((D (fG D E g lam w x y * w⁻¹) - algebraMap ℝ K Cc * D y -
      (D m - 1) * D (fS D E x y)) * w⁻¹) 0 := by
  have ho := hd.ho
  have hw : OrdGe ord w (ord w) := OrdGe.of_eq rfl
  have hwi := OrdGe.of_eq (ho.inv hs.w_ne)
  have h2 := OrdGe.of_eq hd.ord_two
  have hder : ∀ {f : K} {q : ℚ}, f ∈ L → OrdGe ord f q → OrdGe ord (D f) q :=
    fun hf hg => (hd.pr.ordGe_deriv ho hd.hk hs.deriv.zero hf hg).mono (by linarith)
  have hx0 : OrdGe ord x 0 := (hs.pole_x hx hd).1.mono (by linarith)
  have hr : OrdGe ord (x ^ 2 + y ^ 2) (ord w) := by
    rw [hs.sys.energy]
    exact ho.ge_sub ((hd.ordGe_real E).mono ha.le) ((ho.ge_mul hw (hd.ordGe_real _)).mono (by simp))
  have hy2 : OrdGe ord (y ^ 2) (ord w) := by
    have he : y ^ 2 = x ^ 2 + y ^ 2 - x ^ 2 := by ring
    rw [he]
    exact ho.ge_sub hr ((ho.ge_pow hx0 2).mono (by simp [ha.le]))
  have hyb := hd.ordGe_of_sq hy hy2
  have hDm : OrdGe ord (2 * y * w⁻¹) (-ord w / 2) :=
    (ho.ge_mul (ho.ge_mul h2 hyb) hwi).mono (by linarith)
  have hDx := hder hd.xL hx0
  have hDy := hder hd.yL hyb
  have hS : OrdGe ord (fS D E x y) (3 * ord w / 2) := by
    unfold fS
    exact ho.ge_add (ho.ge_sub ((ho.ge_mul hx0 hDy).mono (by linarith))
      ((ho.ge_mul hyb hDx).mono (by linarith)))
      ((ho.ge_mul (ho.ge_add ((hd.ordGe_real E).mono ha.le) hr) hyb).mono (by linarith))
  have hG : OrdGe ord (fG D E g lam w x y) (2 * ord w) := by
    have t1 : OrdGe ord (D x - 2 * y ^ 2) (ord w) :=
      ho.ge_sub (hDx.mono ha.le) ((ho.ge_mul h2 hy2).mono (by simp))
    have t2 : OrdGe ord (D y + 2 * x * y) (ord w) :=
      ho.ge_add (hDy.mono (by linarith)) ((ho.ge_mul (ho.ge_mul h2 hx0) hyb).mono (by linarith))
    unfold fG
    exact ho.ge_sub (ho.ge_sub (ho.ge_sub (ho.ge_add ((hd.ordGe_real g).mono (by linarith))
      ((ho.ge_mul (ho.ge_pow hw 2) (hd.ordGe_real _)).mono (by norm_num)))
      ((ho.ge_pow t1 2).mono (by norm_num))) ((ho.ge_pow t2 2).mono (by norm_num)))
      ((ho.ge_mul (hd.ordGe_real lam) hS).mono (by linarith))
  have hSL := PeriodicMoment.IsMixedArcState.pole_S_mem (E := E) hd
  have hGL : fG D E g lam w x y * w⁻¹ ∈ L := by
    rw [hs.G_eq]
    exact mul_mem (sub_mem (L.algebraMap_mem g)
      (mul_mem (add_mem hd.hL (L.algebraMap_mem lam)) hSL)) (inv_mem hd.wL)
  have hDG := hder hGL (ho.ge_mul hG hwi)
  refine ⟨hDm, ?_⟩
  rw [hs.sys.m_deriv, add_sub_cancel_left]
  refine (ho.ge_mul (ho.ge_sub (ho.ge_sub (hDG.mono (q' := ord w) (by linarith))
    ((ho.ge_mul (hd.ordGe_real Cc) hDy).mono (by linarith)))
    ((ho.ge_mul hDm (hder hSL hS)).mono (by linarith))) hwi).mono (by linarith)

/-- If w has a pole at a pole of time, Dm tends to one. This would
require m to have a pole, which the forcing equation excludes. -/
theorem DriftState.false_of_time_pole
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hx : x ≠ 0) (hy : y ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hd : PoleData D I ord L u θ σ w x y m h)
    (hθ : θ ≤ 0) (ha : ord w < 0) : False := by
  obtain ⟨hDm, hQ0⟩ := hs.bounded_xi hx hy hd hθ ha
  rw [hs.xi_eq_cubic] at hQ0
  have ho := hd.ho
  have hlead : (algebraMap ℝ K p₃ ≠ 0 ∧ ord (algebraMap ℝ K p₃) = 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ 3 * algebraMap ℝ K p₂ ≠ 0 ∧ ord (3 * algebraMap ℝ K p₂) = 0) ∨
      (algebraMap ℝ K p₃ = 0 ∧ algebraMap ℝ K p₂ = 0 ∧ 3 * algebraMap ℝ K p₁ ≠ 0 ∧
        ord (3 * algebraMap ℝ K p₁) = 0) := by
    have hk3 : ∀ c : ℝ, 3 * algebraMap ℝ K c ∈ IntermediateField.adjoin ℝ ({I} : Set K) :=
      fun c => mul_mem (ofNat_mem _ 3) (IntermediateField.algebraMap_mem _ c)
    have h30 : (3 : K) ≠ 0 := by norm_num
    by_cases h3 : p₃ = 0
    · by_cases h2 : p₂ = 0
      · have h1 : p₁ ≠ 0 := fun h1 => hp ⟨h1, h2, h3⟩
        have hne : 3 * algebraMap ℝ K p₁ ≠ 0 := mul_ne_zero h30 ((map_ne_zero _).mpr h1)
        exact Or.inr (Or.inr ⟨by rw [h3, map_zero], by rw [h2, map_zero], hne,
          hd.hk _ (hk3 p₁) hne⟩)
      · have hne : 3 * algebraMap ℝ K p₂ ≠ 0 := mul_ne_zero h30 ((map_ne_zero _).mpr h2)
        exact Or.inr (Or.inl ⟨by rw [h3, map_zero], hne, hd.hk _ (hk3 p₂) hne⟩)
    · have hne : algebraMap ℝ K p₃ ≠ 0 := (map_ne_zero _).mpr h3
      exact Or.inl ⟨hne, hd.hk _ (IntermediateField.algebraMap_mem _ _) hne⟩
  have hm := ordGe_m_of_cubic ho (b := -ord w) (by linarith) (OrdGe.of_eq (ho.inv hs.w_ne))
    (hd.ordGe_real α) (hd.ordGe_real β) (hd.ordGe_real p₀) (hd.ordGe_real p₁)
    (hd.ordGe_real p₂) (hd.ordGe_real p₃) (hd.ordGe_const (ofNat_mem _ 3)) hlead hQ0

  obtain ⟨hnz, he⟩ := ho.add_exact one_ne_zero ho.one hDm (by linarith)
  rw [← hs.sys.m_deriv] at hnz he
  have hm0 : m ≠ 0 := fun h => hnz (by rw [h, hs.deriv.zero])
  have hmo := hm.resolve_left hm0
  by_cases h : ord m = 0
  · exact (hd.pr.ordGe_deriv_unit hd.mL hm0 h).false_of_exact hnz he
      (by linarith [hd.pr.sigma_pos])
  · have := (hd.pr.ord_deriv ho hd.hk hd.mL hm0 h).2
    exact h (by linarith)

/-- Combine regular times with simple and higher poles of time. -/
theorem DriftState.ordGe_S_of_powerRule
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hd : PoleData D I ord L u θ σ w x y m h) :
    OrdGe ord (fS D E x y) 0 := by
  rcases lt_or_ge 0 θ with hθ | hθ
  · rcases lt_or_ge 0 (ord w) with ha | ha
    · exact hs.pole_zero_w hC hE hx hr hd hθ ha
    · rcases lt_or_ge (ord w) (-2 * θ) with ha1 | ha1
      · exact (hs.pole_large hx hy hd hθ ha1).elim
      · exact hs.pole_small hx hy hd hθ ha1 ha
  · rcases le_or_gt 0 (ord w) with ha | ha
    · exact hs.pole_direct hx hy hd hθ ha
    · exact (hs.false_of_time_pole hx hy hp hd hθ ha).elim

end

/-- If `m` and `w`
are algebraically dependent, `S` has no pole for any order of `K` trivial on `ℝ(i)`. An order
trivial on `L = ℝ(i, w, m, x, y, h)` gives `ord S = 0`; otherwise `L` is a function field of one
variable over `ℂ` (`isAlgebraic_stateField`) closed under `D` (`deriv_mem_stateField`), the
power rule holds (`exists_power_rule`), and `ordGe_S_of_powerRule` applies. -/
theorem DriftState.ordGe_S_of_dependent [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hdep : ¬AlgebraicIndependent ℝ ![m, w])
    {ord : K → ℚ} (ho : IsOrder ord)
    (hk : ∀ c ∈ IntermediateField.adjoin ℝ ({I} : Set K), c ≠ 0 → ord c = 0) :
    OrdGe ord (fS D E x y) 0 := by
  set L := IntermediateField.adjoin ℝ ({I, w, m, x, y, h} : Set K)
  have hIL : I ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwL : w ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmL : m ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hxL : x ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hyL : y ∈ L := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hcl : ∀ f ∈ L, D f ∈ L := fun f hf => hs.deriv_mem_stateField hC hr hf
  have hSL : fS D E x y ∈ L := by
    unfold fS
    exact add_mem (sub_mem (mul_mem hxL (hcl _ hyL)) (mul_mem hyL (hcl _ hxL)))
      (mul_mem (add_mem (L.algebraMap_mem E) (add_mem (pow_mem hxL 2) (pow_mem hyL 2))) hyL)
  by_cases hnt : ∃ f ∈ L, f ≠ 0 ∧ ord f ≠ 0
  · have hDw : D w ≠ 0 := by
      rw [hs.sys.w_deriv]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hs.w_ne) hx
    obtain ⟨u, θ, σ, hpr⟩ := exists_power_rule hC.deriv hC.I_sq hC.deriv_I hIL
      ⟨_, Set.toFinite _, rfl⟩ hcl hwL hDw
      (fun f hf => hs.isAlgebraic_stateField hC hx hdep hf) ho hk hnt
    exact hs.ordGe_S_of_powerRule hC hE hx hy hr hp
      ⟨ho, hk, hpr, hwL, hxL, hyL, hmL, hIL, IntermediateField.subset_adjoin ℝ _ (by simp)⟩
  · by_cases hS0 : fS D E x y = 0
    · exact Or.inl hS0
    · have h0 : ord (fS D E x y) = 0 := by
        by_contra h'
        exact hnt ⟨_, hSL, hS0, h'⟩
      exact Or.inr h0.ge

/-- Algebraic dependence of `m, w` makes the first moment constant: `S` has no poles
(`ordGe_S_of_dependent`), hence is constant (`deriv_eq_zero_of_ordGe`). -/
theorem DriftState.dS_eq_zero_of_dependent [hK : CharZero K]
    (hs : DriftState D E g lam Cc α β p₀ p₁ p₂ p₃ w x y m h) (hC : IsComplexConstants D I)
    (hE : 0 < E) (hx : x ≠ 0) (hy : y ≠ 0) (hr : x ^ 2 + y ^ 2 ≠ 0)
    (hp : ¬(p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 0)) (hdep : ¬AlgebraicIndependent ℝ ![m, w]) :
    D (fS D E x y) = 0 :=
  hC.deriv_eq_zero_of_ordGe fun _ ho hk => hs.ordGe_S_of_dependent hC hE hx hy hr hp hdep ho hk

end QS.SliceDrift
