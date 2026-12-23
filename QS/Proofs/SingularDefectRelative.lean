module

public import QS.Defs.SingularOrbit
import QS.Lib.Vector3
import QS.Proofs.SingularDefectProjection
import QS.Proofs.SingularDefectNilpotent
import QS.Proofs.SingularDefectFlat
import QS.Proofs.SingularDefectTransfer
import QS.Proofs.CoreActionSlice
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Algebra.Order.ToIntervalMod

/-! The relative flatness estimate for one function, from the jet
bound of `SingularDefectFlat` and the transfer of `SingularDefectTransfer`.

In an orbit product `X` with `B/F = q ∂_v + Z`, `q ≠ 0`, `V = Z/q`, a smooth `f` on `U` with
`df(B) = 0` and zero action mean pulls back to `g = f ∘ X`, smooth, `2π`-periodic and of zero
mean in `v`, with `dg(1, V) = 0` (`pullback_*`). The Hamiltonian equation gives
`|j| |Z| ≤ |dP| ≤ |DX| |dΨ|`, hence `|V| ≤ C |dΨ|` near the orbit (`speed_bound`). The jet bound
for `g` and the transfer of derivatives through `X` then bound `D^m f` on the image of a thin
product, an open neighbourhood of the orbit. -/

public section

namespace QS.SingularDefect

open Set Filter Topology
open scoped ContDiff

variable {U : Set E3} {B : E3 → E3} {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {x : E3}
  {X : ℝ × ℝ × ℝ → E3} {q j : ℝ × ℝ → ℝ} {Z : ℝ × ℝ → ℝ × ℝ}

/-! ### The pullback to the product -/

theorem pullback_contDiffOn (hX : IsOrbitProduct U Φ x X) {f : E3 → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (f ∘ X) solidCover :=
  hf.comp hX.smooth fun _ hu => product_mem hX hu

theorem pullback_periodic (hΦ : IsFreeCircleAction U Φ K) (hX : IsOrbitProduct U Φ x X)
    (f : E3 → ℝ) (v : ℝ) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    (f ∘ X) (v + 2 * Real.pi, z) = (f ∘ X) (v, z) := by
  simp only [Function.comp_apply]
  rw [product_shift hX hz, product_shift hX hz v,
    hΦ.add_period (product_mem hX (u := (0, z)) hz)]

theorem pullback_mean (hX : IsOrbitProduct U Φ x X) {f : E3 → ℝ}
    (hmean : ∀ y ∈ U, actionMean Φ f y = 0) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    ∫ v in (0 : ℝ)..2 * Real.pi, (f ∘ X) (v, z) = 0 := by
  have h := hmean _ (product_mem hX (u := (0, z)) hz)
  unfold actionMean at h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [div_eq_zero_iff, or_iff_left hπ] at h
  have he : ∫ v in (0 : ℝ)..2 * Real.pi, (f ∘ X) (v, z) =
      ∫ v in (0 : ℝ)..2 * Real.pi, f (Φ v (X (0, z))) := by
    apply intervalIntegral.integral_congr
    intro v _
    simp only [Function.comp_apply]
    rw [product_shift hX hz v]
  rw [he, h]

/-- The pullback is transported by `∂_v + V · ∂_z`. -/
theorem pullback_transport (hU : IsOpen U) (hX : IsOrbitProduct U Φ x X)
    (hP : HasHamiltonianProjection B K Ψ X q j Z) (hq : ∀ z ∈ orbitDisk, q z ≠ 0)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (htr : ∀ y ∈ U, fderiv ℝ f y (B y) = 0)
    {u : ℝ × ℝ × ℝ} (hu : u ∈ solidCover) :
    fderiv ℝ (f ∘ X) u ((1 : ℝ), (q u.2)⁻¹ • Z u.2) = 0 := by
  have hy : X u ∈ U := product_mem hX hu
  have hfd : DifferentiableAt ℝ f (X u) :=
    (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  have hz : u.2 ∈ orbitDisk := hu
  have hq0 := hq u.2 hz
  rw [fderiv_comp u hfd (product_differentiableAt hX hu), ContinuousLinearMap.comp_apply]
  have h1 : ((1 : ℝ), (q u.2)⁻¹ • Z u.2) = (q u.2)⁻¹ • (q u.2, Z u.2) := by
    simp [inv_mul_cancel₀ hq0]
  have hfield := hP.field u.2 hz u.1
  rw [h1, map_smul, ← hfield, map_smul]
  unfold boozerField
  rw [map_smul, htr _ hy, smul_zero, smul_zero]

/-! ### The disk velocity against the primitive -/

/-- Every longitude is one in `[0, 2π]` up to a full turn. -/
theorem product_reduce (hΦ : IsFreeCircleAction U Φ K) (hX : IsOrbitProduct U Φ x X) (v : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    ∃ v' ∈ Icc 0 (2 * Real.pi), X (v, z) = X (v', z) := by
  obtain ⟨k, τ, hτ, hτk⟩ := CoreAction.exists_reduce 0 v
  refine ⟨τ, ⟨hτ.1, by linarith [hτ.2]⟩, ?_⟩
  rw [product_shift hX hz v, product_shift hX hz τ, hτk,
    CoreAction.periodic_action hΦ (product_mem hX (u := (0, z)) hz)]

/-- **`|V| ≤ C |dΨ|`** on the half disk, at every longitude (`ι_Z ω = -dP`). -/
theorem speed_bound (hU : IsOpen U) (hΦ : IsFreeCircleAction U Φ K) (hΨ : ContDiffOn ℝ ∞ Ψ U)
    (hX : IsOrbitProduct U Φ x X) (hP : HasHamiltonianProjection B K Ψ X q j Z)
    (hq : ∀ z ∈ orbitDisk, q z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ ≤ 1 / 2 →
      ‖(q z)⁻¹ • Z z‖ ≤ C * ‖fderiv ℝ Ψ (X (v, z))‖ := by
  set Kz : Set (ℝ × ℝ) := Metric.closedBall 0 (1 / 2) with hKzdef
  have hKz : IsCompact Kz := isCompact_closedBall _ _
  have hKzD : Kz ⊆ orbitDisk := fun z hz =>
    mem_orbitDisk_of_norm_le (by simpa [hKzdef, mem_closedBall_zero_iff] using hz)
  have hKne : Kz.Nonempty := ⟨0, by simp [hKzdef]⟩
  obtain ⟨z₁, hz₁, hmin₁⟩ :=
    hKz.exists_isMinOn hKne ((hP.speed_smooth.continuousOn.mono hKzD).norm)
  obtain ⟨z₂, hz₂, hmin₂⟩ :=
    hKz.exists_isMinOn hKne ((hP.density_smooth.continuousOn.mono hKzD).norm)
  have hcq : 0 < ‖q z₁‖ := norm_pos_iff.2 (hq z₁ (hKzD hz₁))
  have hcj : 0 < ‖j z₂‖ := norm_pos_iff.2 (hP.nonzero z₂ (hKzD hz₂))
  set Ku : Set (ℝ × ℝ × ℝ) := Icc 0 (2 * Real.pi) ×ˢ Kz with hKudef
  have hKu : IsCompact Ku := isCompact_Icc.prod hKz
  have hKuS : Ku ⊆ solidCover := fun u hu => hKzD hu.2
  obtain ⟨M, hM⟩ := hKu.exists_bound_of_continuousOn
    ((hX.smooth.continuousOn_fderiv_of_isOpen CoreAction.isOpen_solidCover (by simp)).mono hKuS)
  set M' := max M 0 with hM'
  refine ⟨‖q z₁‖⁻¹ * (‖j z₂‖⁻¹ * M'), by positivity, fun v z hz => ?_⟩
  have hzK : z ∈ Kz := by simpa [hKzdef, mem_closedBall_zero_iff] using hz
  have hzD := hKzD hzK
  obtain ⟨v', hv', hXv⟩ := product_reduce hΦ hX v hzD
  rw [hXv]
  have hu : ((v', z) : ℝ × ℝ × ℝ) ∈ solidCover := hzD
  have hy : X (v', z) ∈ U := product_mem hX hu
  have hΨd : DifferentiableAt ℝ Ψ (X (v', z)) :=
    (hΨ.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
  -- `dP = dΨ ∘ DX ∘ inr`
  have hdP : HasFDerivAt (diskPrimitive X Ψ) ((fderiv ℝ Ψ (X (v', z))).comp
      ((fderiv ℝ X (v', z)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)))) z := by
    have h1 : HasFDerivAt (fun z : ℝ × ℝ => ((v', z) : ℝ × ℝ × ℝ))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) z := hasFDerivAt_prodMk_right v' z
    have h2 := (product_differentiableAt hX hu).hasFDerivAt.comp z h1
    have h3 := hΨd.hasFDerivAt.comp z h2
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_orbitDisk.mem_nhds hzD] with z' hz'
    exact (hP.primitive z' hz' v').symm
  -- the Hamiltonian equation at `w = (-Z₂, Z₁)`
  have hham := hP.hamiltonian z hzD (-(Z z).2, (Z z).1)
  rw [hdP.fderiv] at hham
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at hham
  set a := (Z z).1 with ha
  set b := (Z z).2 with hb
  set N := ‖Z z‖ with hN
  have hNab : N = max |a| |b| := by
    rw [hN, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hw : ‖(((0 : ℝ), ((-b, a) : ℝ × ℝ)) : ℝ × ℝ × ℝ)‖ = N := by
    rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      hNab, max_comm |b| |a|]
    exact max_eq_right (le_trans (abs_nonneg a) (le_max_left _ _))
  have hDX : ‖fderiv ℝ X (v', z)‖ ≤ M' :=
    (hM (v', z) ⟨hv', hzK⟩).trans (le_max_left _ _)
  have hdΨ := norm_nonneg (fderiv ℝ Ψ (X (v', z)))
  have hbound : |j z * (a * a - b * -b)| ≤ ‖fderiv ℝ Ψ (X (v', z))‖ * (M' * N) := by
    rw [hham, abs_neg, ← Real.norm_eq_abs]
    refine ((fderiv ℝ Ψ (X (v', z))).le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hdΨ
    refine ((fderiv ℝ X (v', z)).le_opNorm _).trans ?_
    rw [hw]
    exact mul_le_mul_of_nonneg_right hDX (norm_nonneg _)
  have hN2 : N ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rw [hNab]
    rcases le_total |a| |b| with h | h
    · rw [max_eq_right h, sq_abs]; nlinarith [sq_nonneg a]
    · rw [max_eq_left h, sq_abs]; nlinarith [sq_nonneg b]
  have hjz : ‖j z₂‖ ≤ |j z| := by
    have := hmin₂ hzK
    simpa [Real.norm_eq_abs] using this
  have hN0 : 0 ≤ N := norm_nonneg _
  have hkey : ‖j z₂‖ * N ≤ ‖fderiv ℝ Ψ (X (v', z))‖ * M' := by
    rcases hN0.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have hab : a * a - b * -b = a ^ 2 + b ^ 2 := by ring
      have h1 : |j z * (a * a - b * -b)| = |j z| * (a ^ 2 + b ^ 2) := by
        rw [hab, abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))]
      rw [h1] at hbound
      have h2 : ‖j z₂‖ * N ^ 2 ≤ ‖fderiv ℝ Ψ (X (v', z))‖ * M' * N := by
        calc ‖j z₂‖ * N ^ 2 ≤ |j z| * (a ^ 2 + b ^ 2) :=
              mul_le_mul hjz hN2 (sq_nonneg _) (abs_nonneg _)
          _ ≤ _ := by rw [mul_assoc]; exact hbound
      nlinarith
  have hqz : ‖q z₁‖ ≤ ‖q z‖ := hmin₁ hzK
  have hNle : N ≤ ‖j z₂‖⁻¹ * (M' * ‖fderiv ℝ Ψ (X (v', z))‖) := by
    rw [le_inv_mul_iff₀ hcj]; linarith
  rw [norm_smul, norm_inv, mul_assoc]
  calc ‖q z‖⁻¹ * N ≤ ‖q z₁‖⁻¹ * N :=
        mul_le_mul_of_nonneg_right (inv_anti₀ hcq hqz) hN0
    _ ≤ ‖q z₁‖⁻¹ * (‖j z₂‖⁻¹ * (M' * ‖fderiv ℝ Ψ (X (v', z))‖)) :=
        mul_le_mul_of_nonneg_left hNle (by positivity)
    _ = _ := by ring

/-! ### Assembly -/

/-- The jet bounds of `jet_flat_of_transport` up to a given order, with one radius and one
constant. -/
theorem jet_flat_upto {g : ℝ × ℝ × ℝ → ℝ} {V : ℝ × ℝ → ℝ × ℝ}
    (hg : ContDiffOn ℝ ∞ g solidCover) (hV : ContDiffOn ℝ ∞ V orbitDisk)
    (hV0 : V (0, 0) = 0) (hnil : ∀ w : ℝ × ℝ, fderiv ℝ V (0, 0) (fderiv ℝ V (0, 0) w) = 0)
    (hper : ∀ v : ℝ, ∀ z ∈ orbitDisk, g (v + 2 * Real.pi, z) = g (v, z))
    (hmean : ∀ z ∈ orbitDisk, ∫ v in (0 : ℝ)..2 * Real.pi, g (v, z) = 0)
    (htr : ∀ u ∈ solidCover, fderiv ℝ g u ((1 : ℝ), V u.2) = 0) (m n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≤ m, ∀ v : ℝ, ∀ z : ℝ × ℝ, ‖z‖ < r →
      ‖iteratedFDeriv ℝ k g (v, z)‖ ≤ C * ‖V z‖ ^ n := by
  have hJ := jet_flat_of_transport hg hV hV0 hnil hper hmean htr
  induction m with
  | zero =>
    obtain ⟨r, hr, C, hb⟩ := hJ 0 n
    refine ⟨r, hr, max C 0, le_max_right _ _, fun k hk v z hz => ?_⟩
    rw [Nat.le_zero.1 hk]
    exact (hb v z hz).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  | succ m ih =>
    obtain ⟨r₁, hr₁, C₁, hC₁, hb₁⟩ := ih
    obtain ⟨r₂, hr₂, C₂, hb₂⟩ := hJ (m + 1) n
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, max C₁ (max C₂ 0), le_max_of_le_left hC₁,
      fun k hk v z hz => ?_⟩
    have hpow : 0 ≤ ‖V z‖ ^ n := by positivity
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact (hb₁ k (Nat.lt_succ_iff.1 hlt) v z (lt_of_lt_of_le hz (min_le_left _ _))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hpow)
    · rw [le_antisymm hk hge]
      exact (hb₂ v z (lt_of_lt_of_le hz (min_le_right _ _))).trans
        (mul_le_mul_of_nonneg_right
          ((le_max_left C₂ 0).trans (le_max_right _ _)) hpow)

/-- **Relative flatness of a transported mean-zero function**, from `jet_flat_of_transport` and
`iteratedFDeriv_le_of_product'`. -/
theorem relative_bound_of_product (hU : IsOpen U) (hΦ : IsFreeCircleAction U Φ K)
    (hΨ : IsActionPrimitive U B K Ψ) (hX : IsOrbitProduct U Φ x X)
    (hP : HasHamiltonianProjection B K Ψ X q j Z) (hq : ∀ z ∈ orbitDisk, q z ≠ 0)
    (hnil : ∀ v : ℝ × ℝ, fderiv ℝ (fun z => (q z)⁻¹ • Z z) (0, 0)
      (fderiv ℝ (fun z => (q z)⁻¹ • Z z) (0, 0) v) = 0)
    {f : E3 → ℝ} (hf : ContDiffOn ℝ ∞ f U) (htr : ∀ y ∈ U, fderiv ℝ f y (B y) = 0)
    (hmean : ∀ y ∈ U, actionMean Φ f y = 0) :
    ∀ m n : ℕ, ∃ W : Set E3, IsOpen W ∧ Set.range (fun v => Φ v x) ⊆ W ∧ W ⊆ U ∧
      ∃ C : ℝ, 0 < C ∧ ∀ y ∈ W, ‖iteratedFDeriv ℝ m f y‖ ≤ C * ‖fderiv ℝ Ψ y‖ ^ n := by
  intro m n
  have hVs : ContDiffOn ℝ ∞ (fun z => (q z)⁻¹ • Z z) orbitDisk :=
    (hP.speed_smooth.inv hq).smul hP.projected_smooth
  have hV0 : (fun z => (q z)⁻¹ • Z z) (0, 0) = 0 := by
    simp only [hP.center, smul_zero]
  obtain ⟨r₁, hr₁, C₁, hC₁, hb₁⟩ := jet_flat_upto (pullback_contDiffOn hX hf) hVs hV0 hnil
    (fun v z hz => pullback_periodic hΦ hX f v hz) (fun z hz => pullback_mean hX hmean hz)
    (fun u hu => pullback_transport hU hX hP hq hf htr hu) m n
  obtain ⟨r₂, hr₂, C₂, hb₂⟩ := iteratedFDeriv_le_of_product' hU hX hf m
  obtain ⟨C₃, hC₃, hb₃⟩ := speed_bound hU hΦ hΨ.smooth hX hP hq
  set ρ : ℝ := min (min r₁ r₂) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hr₁ hr₂) (by norm_num)
  have hρ1 : ρ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hXρ := shrink_product hX hρ0 hρ1
  set C₂' := max C₂ 0 with hC₂'
  refine ⟨(fun u : ℝ × ℝ × ℝ => X (u.1, ρ • u.2)) '' solidCover, hXρ.isOpen, ?_, hXρ.subset,
    C₂' * ((m + 1) * C₁) * C₃ ^ n + 1, by positivity, ?_⟩
  · rintro _ ⟨v, rfl⟩
    have h00 : ((0 : ℝ), (0 : ℝ)) ∈ orbitDisk := disk_zero_mem
    refine ⟨(v, (0, 0)), h00, ?_⟩
    show X (v, ρ • ((0 : ℝ), (0 : ℝ))) = Φ v x
    rw [show ρ • ((0 : ℝ), (0 : ℝ)) = ((0 : ℝ), (0 : ℝ)) by simp, product_shift hX h00 v,
      hX.base]
  · rintro _ ⟨u, hu, rfl⟩
    set z := ρ • u.2 with hz
    have hu1 : ‖u.2‖ < 1 := CoreAction.norm_lt_one_of_mem_solidCover hu
    have hzρ : ‖z‖ < ρ := by
      rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]
      calc ρ * ‖u.2‖ < ρ * 1 := mul_lt_mul_of_pos_left hu1 hρ0
        _ = ρ := mul_one ρ
    have hz1 : ‖z‖ < r₁ := hzρ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hz2 : ‖z‖ < r₂ := hzρ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hz3 : ‖z‖ ≤ 1 / 2 := hzρ.le.trans (min_le_right _ _)
    show ‖iteratedFDeriv ℝ m f (X (u.1, z))‖ ≤ _ * ‖fderiv ℝ Ψ (X (u.1, z))‖ ^ n
    set D := ‖fderiv ℝ Ψ (X (u.1, z))‖ with hD
    have hD0 : 0 ≤ D := norm_nonneg _
    set Vz := ‖(q z)⁻¹ • Z z‖ with hVz
    have hsum : ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (u.1, z)‖ ≤
        (m + 1) * (C₁ * Vz ^ n) := by
      calc ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (u.1, z)‖
          ≤ ∑ _k ∈ Finset.range (m + 1), C₁ * Vz ^ n :=
            Finset.sum_le_sum fun k hk =>
              hb₁ k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) u.1 z hz1
        _ = (m + 1) * (C₁ * Vz ^ n) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
    have hVpow : Vz ^ n ≤ C₃ ^ n * D ^ n := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb₃ u.1 z hz3) n
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (u.1, z)‖ :=
      Finset.sum_nonneg fun _ _ => norm_nonneg _
    calc ‖iteratedFDeriv ℝ m f (X (u.1, z))‖
        ≤ C₂ * ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (u.1, z)‖ :=
          hb₂ u.1 z hz2
      _ ≤ C₂' * ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k (f ∘ X) (u.1, z)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsum0
      _ ≤ C₂' * ((m + 1) * (C₁ * Vz ^ n)) :=
          mul_le_mul_of_nonneg_left hsum (le_max_right _ _)
      _ ≤ C₂' * ((m + 1) * (C₁ * (C₃ ^ n * D ^ n))) := by
          gcongr
      _ = C₂' * ((m + 1) * C₁) * C₃ ^ n * D ^ n := by ring
      _ ≤ (C₂' * ((m + 1) * C₁) * C₃ ^ n + 1) * D ^ n := by
          nlinarith [pow_nonneg hD0 n]

end QS.SingularDefect
