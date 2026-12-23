module

public import QS.Proofs.MagneticTimeBounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! One step of the estimate: for `n ≥ 2`, `R/2 ≤ r < R` and `r' = r + (R − r)/n`,

`‖Xₙ‖_r ≤ K (63 K Σ ‖Xᵢ‖_{r'} ‖Xₙ₋ᵢ‖_{r'} + 6 K² Σ ‖Xᵢ‖_{r'} ‖Xⱼ‖_{r'} ‖Xₙ₋ᵢ₋ⱼ‖_{r'}
  + 9 K (R − r)⁻¹ ‖Xₙ₋₁‖_{r'} ‖B‖_R)`,

from the div–curl estimate, (R1), (R2) and `aₙ = Xₙ₋₁ B / n` (R0). Here `‖X‖_r = msum N r X`. -/

public section

namespace QS.MagneticTime

open Set Finset
open scoped Nat ContDiff

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {x₀ : E3} {R K : ℝ}
  {N : ℝ → (E3 → ℝ) → ℝ}

/-- The div–curl estimate applied to `aₙ = bₙ / n!`. -/
theorem step_divCurl (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (n : ℕ) {r δ : ℝ}
    (hr : R / 2 ≤ r) (hδ : 0 < δ) (hrδ : r + δ ≤ R) :
    msum N r (jac B n) ≤ K * (N (r + δ) (fun y => ∑ a, jac B n y a a) +
      ∑ a, ∑ b, N (r + δ) (fun y => jac B n y a b - jac B n y b a) +
      δ⁻¹ * ∑ a, N (r + δ) (fun y => ((n ! : ℝ))⁻¹ * lieCoeff B n y a)) := by
  have hU := h.isOpen
  have hB := h.field_smooth
  set v : E3 → E3 := fun y => ((n ! : ℝ))⁻¹ • lieCoeff B n y with hvdef
  have hv : ContDiffOn ℝ ∞ v U := (contDiffOn_lieCoeff hU hB n).const_smul _
  have hd : ∀ y ∈ U, ∀ a b : Fin 3,
      fderiv ℝ v y (EuclideanSpace.single b 1) a = jac B n y a b := by
    intro y hy a b
    have hdiff : DifferentiableAt ℝ (lieCoeff B n) y :=
      ((contDiffOn_lieCoeff hU hB n).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hf := hdiff.hasFDerivAt.const_smul ((n ! : ℝ))⁻¹
    have e : (fun y => ((n ! : ℝ))⁻¹ • lieCoeff B n y) = ((n ! : ℝ))⁻¹ • lieCoeff B n := rfl
    rw [hvdef, e, hf.fderiv]
    simp [jac]
  have key := hN.divCurl r δ v hr hδ hrδ hv
  have e1 : ∑ a : Fin 3, ∑ b : Fin 3, N r (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a) =
      msum N r (jac B n) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      hN.congr r _ _ fun y hy => hd y hy a b
  have e2 : N (r + δ) (fun y => ∑ a : Fin 3, fderiv ℝ v y (EuclideanSpace.single a 1) a) =
      N (r + δ) (fun y => ∑ a, jac B n y a a) :=
    hN.congr _ _ _ fun y hy => Finset.sum_congr rfl fun a _ => hd y hy a a
  have e3 : ∑ a : Fin 3, ∑ b : Fin 3, N (r + δ) (fun y => fderiv ℝ v y (EuclideanSpace.single b 1) a -
      fderiv ℝ v y (EuclideanSpace.single a 1) b) =
      ∑ a, ∑ b, N (r + δ) (fun y => jac B n y a b - jac B n y b a) :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      hN.congr _ _ _ fun y hy => by simp only [hd y hy a b, hd y hy b a]
  have e4 : ∑ a : Fin 3, N (r + δ) (fun y => v y a) =
      ∑ a, N (r + δ) (fun y => ((n ! : ℝ))⁻¹ * lieCoeff B n y a) :=
    Finset.sum_congr rfl fun a _ => by
      congr 1
  rw [e1, e2, e3, e4] at key
  exact key

/-- The trace of `Xₙ` through (R1). -/
theorem step_trace (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) :
    N r (fun y => ∑ a, jac B n y a a) ≤
      ∑ i ∈ Ioo 0 n, 9 * K * msum N r (jac B i) * msum N r (jac B (n - i)) +
      ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
        6 * (K * K) * msum N r (jac B i) * msum N r (jac B j) * msum N r (jac B (n - i - j)) := by
  have hX := contDiffOn_jac h.isOpen h.field_smooth
  rw [hN.congr r _ (fun y => -(∑ i ∈ Ioo 0 n, sigma2 (jac B i y) (jac B (n - i) y)) -
        ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
          mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y))
      fun y hy => trace_jac_rec h hn hy]
  have hS : ∀ i, ContDiffOn ℝ ∞ (fun y => sigma2 (jac B i y) (jac B (n - i) y)) U := fun i =>
    contDiffOn_sigma2 (hX i) (hX (n - i))
  have hM : ∀ i j, ContDiffOn ℝ ∞
      (fun y => mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y)) U := fun i j =>
    contDiffOn_mixedDet (hX i) (hX j) (hX (n - i - j))
  have hS' : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ Ioo 0 n, sigma2 (jac B i y) (jac B (n - i) y)) U :=
    ContDiffOn.sum fun i _ => hS i
  have hM' : ∀ i, ContDiffOn ℝ ∞ (fun y => ∑ j ∈ Ioo 0 (n - i),
      mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y)) U := fun i =>
    ContDiffOn.sum fun j _ => hM i j
  have hM'' : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ Ioo 0 n, ∑ j ∈ Ioo 0 (n - i),
      mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y)) U :=
    ContDiffOn.sum fun i _ => hM' i
  refine (hN.sub_le r hS'.neg hM'').trans ?_
  refine add_le_add ((hN.neg_le r hS').trans ?_) ?_
  · refine (hN.sum_le r _ (f := fun i y => sigma2 (jac B i y) (jac B (n - i) y))
      fun i _ => hS i).trans ?_
    exact Finset.sum_le_sum fun i _ => hN.sigma2_le hK hr1 hr2 (hX i) (hX (n - i))
  · refine (hN.sum_le r _ (f := fun i y => ∑ j ∈ Ioo 0 (n - i),
      mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y)) fun i _ => hM' i).trans ?_
    refine Finset.sum_le_sum fun i _ => ?_
    refine (hN.sum_le r _ (f := fun j y => mixedDet (jac B i y) (jac B j y) (jac B (n - i - j) y))
      fun j _ => hM i j).trans ?_
    exact Finset.sum_le_sum fun j _ => hN.mixedDet_le hK hr1 hr2 (hX i) (hX j) (hX (n - i - j))

/-- The antisymmetric part of `Xₙ` through (R2). -/
theorem step_skew (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {n : ℕ}
    (hn : 2 ≤ n) {r : ℝ} (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) :
    ∑ a, ∑ b, N r (fun y => jac B n y a b - jac B n y b a) ≤
      ∑ i ∈ Ioo 0 n, 54 * K * msum N r (jac B i) * msum N r (jac B (n - i)) := by
  have hX := contDiffOn_jac h.isOpen h.field_smooth
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  set T : ℝ := ∑ i ∈ Ioo 0 n, 6 * K * msum N r (jac B i) * msum N r (jac B (n - i)) with hT
  have hab : ∀ a b : Fin 3, N r (fun y => jac B n y a b - jac B n y b a) ≤ T := by
    intro a b
    set S : ℕ → E3 → ℝ := fun i y =>
      ∑ c, (jac B i y c a * jac B (n - i) y c b - jac B (n - i) y c a * jac B i y c b) with hSdef
    have hS : ∀ i, ContDiffOn ℝ ∞ (S i) U := fun i => contDiffOn_skewEntry (hX i) (hX (n - i)) a b
    have hW : ∀ i, ContDiffOn ℝ ∞ (fun y => ((n - i : ℕ) : ℝ) * S i y) U := fun i =>
      contDiffOn_const.mul (hS i)
    have hsum : ContDiffOn ℝ ∞ (fun y => ∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * S i y) U :=
      ContDiffOn.sum fun i _ => hW i
    rw [hN.congr r _ (fun y => (n : ℝ)⁻¹ * -(∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * S i y))
      fun y hy => by
        have := skew_jac_rec h hn hy a b
        simp only [hSdef]
        rw [← this]
        field_simp]
    refine (hN.cmul_le r _ hsum.neg).trans ?_
    rw [abs_of_pos (inv_pos.2 hn0)]
    have h1 := hN.neg_le r hsum
    have h2 := hN.sum_le r (Ioo 0 n) (f := fun i y => ((n - i : ℕ) : ℝ) * S i y) fun i _ => hW i
    have h3 : ∑ i ∈ Ioo 0 n, N r (fun y => ((n - i : ℕ) : ℝ) * S i y) ≤
        (n : ℝ) * T := by
      rw [hT, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      refine (hN.cmul_le r _ (hS i)).trans ?_
      have hi' : i < n := (Finset.mem_Ioo.1 hi).2
      have hc : |((n - i : ℕ) : ℝ)| ≤ n := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast Nat.sub_le n i
      have hSb := hN.skewEntry_le hK hr1 hr2 (hX i) (hX (n - i)) a b
      have hSn := hN.nonneg r (S i)
      calc |((n - i : ℕ) : ℝ)| * N r (S i) ≤ n * N r (S i) := by gcongr
        _ ≤ n * (6 * K * msum N r (jac B i) * msum N r (jac B (n - i))) := by
            gcongr
    calc (n : ℝ)⁻¹ * N r (fun y => -∑ i ∈ Ioo 0 n, ((n - i : ℕ) : ℝ) * S i y)
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * T) := by
          gcongr
          linarith
      _ = T := by field_simp
  calc ∑ a, ∑ b, N r (fun y => jac B n y a b - jac B n y b a) ≤ ∑ _a : Fin 3, ∑ _b : Fin 3, T :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hab a b
    _ = 9 * T := by simp; ring
    _ = ∑ i ∈ Ioo 0 n, 54 * K * msum N r (jac B i) * msum N r (jac B (n - i)) := by
        rw [hT, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring

/-- `aₙ = Xₙ₋₁ B / n` (R0). -/
theorem step_av (h : IsScalarMHD U B p) (hN : NormScale U x₀ R K N) (hK : 0 ≤ K) {n : ℕ}
    (hn : 1 ≤ n) {r : ℝ} (hr1 : R / 2 ≤ r) (hr2 : r ≤ R) :
    ∑ a, N r (fun y => ((n ! : ℝ))⁻¹ * lieCoeff B n y a) ≤
      (n : ℝ)⁻¹ * (9 * (K * msum N r (jac B (n - 1)) * ∑ b, N r (fun y => B y b))) := by
  have hX := contDiffOn_jac h.isOpen h.field_smooth
  have hBc : ∀ b, ContDiffOn ℝ ∞ (fun y => B y b) U := fun b =>
    (EuclideanSpace.proj b : E3 →L[ℝ] ℝ).contDiff.comp_contDiffOn h.field_smooth
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hn0 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  set β := K * msum N r (jac B m) * ∑ b, N r (fun y => B y b) with hβ
  have hterm : ∀ a, N r (fun y => (((m + 1)! : ℝ))⁻¹ * lieCoeff B (m + 1) y a) ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * (3 * β) := by
    intro a
    have e : (fun y => (((m + 1)! : ℝ))⁻¹ * lieCoeff B (m + 1) y a) =
        fun y => ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ b, jac B m y a b * B y b := by
      funext y; exact lieCoeff_succ_apply B m y a
    rw [e]
    have hs : ContDiffOn ℝ ∞ (fun y => ∑ b, jac B m y a b * B y b) U :=
      ContDiffOn.sum fun b _ => (hX m a b).mul (hBc b)
    refine (hN.cmul_le r _ hs).trans ?_
    rw [abs_of_pos (inv_pos.2 hn0)]
    gcongr
    exact hN.mulVec_le hK hr1 hr2 (hX m) hBc a
  calc ∑ a, N r (fun y => (((m + 1)! : ℝ))⁻¹ * lieCoeff B (m + 1) y a)
      ≤ ∑ _a : Fin 3, ((m + 1 : ℕ) : ℝ)⁻¹ * (3 * β) := Finset.sum_le_sum fun a _ => hterm a
    _ = ((m + 1 : ℕ) : ℝ)⁻¹ * (9 * β) := by simp; ring

end QS.MagneticTime
