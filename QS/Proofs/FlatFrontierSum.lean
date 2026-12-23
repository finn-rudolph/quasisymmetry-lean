module

public import QS.Defs.FrontierErrors
public import QS.Proofs.ZeroJoinSlab
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.LeftRightNhds

/-! Summing the modes at a flat frontier.

The mode estimates are stated for the Cartesian components of the azimuthal modes of the
departure in the rotating frame, `azimuthalMode o e v x i n` (ZeroJoinSlab). The frame
`T, N_⊥, R` is equivariant, so these modes are the frame modes `a_{T,n}, d_n, u_n`
times bounded vectors (`azimuthalMode_frame`, ZeroJoinFrame). Passing to Cartesian components
only changes the constant.

* `FlatCollar.HighModes`: high frequencies at every point of the level `ψ = τ`.
* `FlatCollar.FixedModes`: fixed nonzero frequencies on the whole slab `D_τ`, with `τ^M` in place
  of `τ^{M-1}`.
* The zero mode is the rotating mean, bounded by `FlatFrontierEstimates`.

In `exists_departure_eq_zero` the summed estimate `F_τ ≤ K F_τ^{1+η}` at a level where the
maximum is attained, and `F_τ → 0`, give `F_τ = 0` for some `τ > 0`. -/

@[expose] public section

namespace QS.FlatCollar

open Filter Topology Set Real

/-- For the high modes there are `η > 0`, `κ` and `N₁`, and for every `m` a
constant, such that on the level `ψ = τ` the modes with `|n| ≥ N₁` are at most
`C |n|^{κ-m} F_τ^{1+η}`, for all small `τ`. -/
def HighModes (d : FlatCollar) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ (κ : ℝ) (N₁ : ℕ), ∀ m : ℕ, ∃ C : ℝ, ∃ τ₁ ∈ Ioc 0 d.ε,
    ∀ τ ∈ Ioc 0 τ₁, ∀ μ φ : ℝ, ∀ i : Fin 3, ∀ n : ℤ, n ≠ 0 → (N₁ : ℝ) ≤ |(n : ℝ)| →
      ‖azimuthalMode d.o d.e d.departure (d.χ (τ, μ, φ)) i n‖ ≤
        C * |(n : ℝ)| ^ (κ - m) * d.F τ ^ (1 + η)

/-- Each fixed nonzero mode is at most `C τ^M F_τ^{3/2}` on the slab,
for every `M`, with constants depending on `n` and `M`. -/
def FixedModes (d : FlatCollar) : Prop :=
  ∀ n : ℤ, n ≠ 0 → ∀ M : ℕ, ∃ C : ℝ, ∃ τₙ ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 τₙ, ∀ x ∈ d.slab τ,
    ∀ i : Fin 3, ‖azimuthalMode d.o d.e d.departure x i n‖ ≤ C * τ ^ M * d.F τ ^ ((3 : ℝ) / 2)

variable {d : FlatCollar}

private theorem strip_subset_box {τ : ℝ} (hτ : τ ≤ d.ε) : strip τ ⊆ d.box := by
  rintro u ⟨hu, -⟩
  have hε : 0 ≤ d.ε := hu.1.trans (hu.2.trans hτ)
  exact ⟨⟨by linarith [hu.1], hu.2.trans hτ⟩, Set.mem_univ _⟩

private theorem slab_mono {τ τ' : ℝ} (h : τ ≤ τ') : d.slab τ ⊆ d.slab τ' := by
  rintro _ ⟨u, ⟨hu, -⟩, rfl⟩
  exact ⟨u, ⟨⟨hu.1, hu.2.trans h⟩, Set.mem_univ _⟩, rfl⟩

private theorem mem_slab_level {τ μ φ : ℝ} (hτ : 0 ≤ τ) : d.χ (τ, μ, φ) ∈ d.slab τ :=
  ⟨(τ, μ, φ), ⟨⟨hτ, le_rfl⟩, Set.mem_univ _⟩, rfl⟩

private theorem continuousOn_departure (hv : d.Valid) : ContinuousOn d.departure d.V := by
  have hZ : ContinuousOn d.Z d.V :=
    hv.frontier.translation.action.generator_smooth.continuousOn
  have hR : Continuous (rotationField d.o d.e) := by
    have : rotationField d.o d.e = fun y => crossLeftCLM d.e (y - d.o) := by
      funext y; rw [crossLeftCLM_apply]; rfl
    rw [this]; fun_prop
  exact hZ.sub hR.continuousOn

private theorem rotatePoint_mem_V (hv : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε) {x : E3} (hx : x ∈ d.slab τ)
    (φ : ℝ) : rotatePoint d.o d.e φ x ∈ d.V := by
  obtain ⟨u, hu, rfl⟩ := hx
  exact hv.sub (hv.stable _ (hv.chart u (strip_subset_box hτ hu)).2.2.1 φ)

private theorem norm_le_two_of_forall {x : E3} {b : ℝ} (h : ∀ i, |x i| ≤ b) : ‖x‖ ≤ 2 * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (h 0)
  rw [EuclideanSpace.norm_eq]
  have hsq : ∀ i, ‖x i‖ ^ 2 ≤ b ^ 2 := fun i => by
    rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  have hsum : ∑ i, ‖x i‖ ^ 2 ≤ (2 * b) ^ 2 := by
    rw [Fin.sum_univ_three]
    nlinarith [hsq 0, hsq 1, hsq 2]
  calc √(∑ i, ‖x i‖ ^ 2) ≤ √((2 * b) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 2 * b := Real.sqrt_sq (by positivity)

/-- Fourier inversion at one point of the slab: weighted bounds on all modes bound the
departure. -/
private theorem norm_departure_le_of_modes (hv : d.Valid) {τ b : ℝ} (hτ : τ ≤ d.ε) {x : E3}
    (hx : x ∈ d.slab τ)
    (hb : ∀ i n, ‖azimuthalMode d.o d.e d.departure x i n‖ ≤ b * modeWeight n) :
    ‖d.departure x‖ ≤ 2 * (b * ∑' n : ℤ, modeWeight n) := by
  have hc : Continuous (rotatingPullback d.o d.e d.departure x) :=
    continuous_rotatingPullback (continuousOn_departure hv) (rotatePoint_mem_V hv hτ hx)
  refine norm_le_two_of_forall fun i => ?_
  have hci : Continuous fun φ => ((rotatingPullback d.o d.e d.departure x φ i : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((PiLp.continuous_apply 2 _ i).comp hc)
  have hper : Function.Periodic
      (fun φ => ((rotatingPullback d.o d.e d.departure x φ i : ℝ) : ℂ)) (2 * π) :=
    fun φ => by simp only [rotatingPullback_periodic d.o d.e d.departure x φ]
  have h := norm_le_of_modeWeight_bound two_pi_pos hci hper (b := b) (fun n => hb i n)
  simpa only [rotatingPullback_zero, Complex.norm_real, Real.norm_eq_abs] using h

/-- The zero mode is the rotating mean. -/
private theorem azimuthalMode_zero_eq {o e : E3} {v : E3 → E3} {x : E3}
    (hc : Continuous (rotatingPullback o e v x)) (i : Fin 3) :
    azimuthalMode o e v x i 0 =
      ((((2 * π)⁻¹ • ∫ φ in (0 : ℝ)..2 * π, rotatingPullback o e v x φ) i : ℝ) : ℂ) := by
  unfold azimuthalMode
  rw [fourierCoeffOn_eq_integral _ _ two_pi_pos]
  simp only [neg_zero, fourier_zero, one_smul, sub_zero]
  rw [intervalIntegral.integral_ofReal]
  have hcomm : (∫ φ in (0 : ℝ)..2 * π, rotatingPullback o e v x φ) i =
      ∫ φ in (0 : ℝ)..2 * π, rotatingPullback o e v x φ i :=
    ((EuclideanSpace.proj i : E3 →L[ℝ] ℝ).intervalIntegral_comp_comm
      (hc.intervalIntegrable _ _)).symm
  rw [PiLp.smul_apply, hcomm, smul_eq_mul, Complex.real_smul]
  push_cast
  ring

private theorem norm_azimuthalMode_zero_le (hv : d.Valid) {τ : ℝ} (hτ : τ ≤ d.ε) {x : E3}
    (hx : x ∈ d.slab τ) (i : Fin 3) :
    ‖azimuthalMode d.o d.e d.departure x i 0‖ ≤ ‖d.rotatingMean x‖ := by
  have hc : Continuous (rotatingPullback d.o d.e d.departure x) :=
    continuous_rotatingPullback (continuousOn_departure hv) (rotatePoint_mem_V hv hτ hx)
  rw [azimuthalMode_zero_eq hc i, Complex.norm_real]
  exact PiLp.norm_apply_le _ i

private theorem F_nonneg (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) : 0 ≤ d.F τ := by
  obtain ⟨y, -, hy⟩ := (hv.maximum τ hτ).1
  rw [← hy]; exact norm_nonneg _

private theorem norm_le_F (hv : d.Valid) {τ : ℝ} (hτ : τ ∈ Ioc 0 d.ε) {x : E3} (hx : x ∈ d.slab τ) :
    ‖d.departure x‖ ≤ d.F τ :=
  (hv.maximum τ hτ).2 ⟨x, hx, rfl⟩

private theorem F_mono (hv : d.Valid) {τ τ' : ℝ} (hτ : τ ∈ Ioc 0 d.ε) (hτ' : τ' ∈ Ioc 0 d.ε)
    (h : τ ≤ τ') : d.F τ ≤ d.F τ' := by
  obtain ⟨y, hy, hyF⟩ := (hv.maximum τ hτ).1
  rw [← hyF]
  exact norm_le_F hv hτ' (slab_mono h hy)

/-- Rapid decay of the slab maxima, the rotating mean bound, the high modes and the fixed
modes force the departure to vanish on a slab. -/
theorem exists_departure_eq_zero (hv : d.Valid)
    (hC1 : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    (hmean : ∀ γ ∈ Ioo (0 : ℝ) 1, ∃ C : ℝ, 0 < C ∧ ∃ η ∈ Ioc 0 d.ε,
      ∀ τ ∈ Ioc 0 η, ∀ x ∈ d.slab τ, ‖d.rotatingMean x‖ ≤ C * d.F τ ^ (2 - γ))
    (hhigh : d.HighModes) (hfixed : d.FixedModes) :
    ∃ τ ∈ Ioc 0 d.ε, d.F τ = 0 := by
  obtain ⟨η, hη, κ, N₁, hH⟩ := hhigh
  obtain ⟨Ch, ah, hah, hHb⟩ := hH (⌈κ⌉₊ + 2)
  obtain ⟨C₀, hC₀, a₀, ha₀, hM⟩ := hmean (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨C₁, hC₁, hF1⟩ := hC1 1
  have hfix0 : ∀ n : ℤ, ∃ C a : ℝ, n ≠ 0 → a ∈ Ioc 0 d.ε ∧ ∀ τ ∈ Ioc 0 a, ∀ x ∈ d.slab τ,
      ∀ i : Fin 3, ‖azimuthalMode d.o d.e d.departure x i n‖ ≤
        C * τ ^ (0 : ℕ) * d.F τ ^ ((3 : ℝ) / 2) := by
    intro n
    by_cases hn : n = 0
    · exact ⟨0, 0, fun h => absurd hn h⟩
    · obtain ⟨C, a, ha, h⟩ := hfixed n hn 0
      exact ⟨C, a, fun _ => ⟨ha, h⟩⟩
  choose Cf af hf using hfix0
  set S : Finset ℤ := (Finset.Icc (-(N₁ : ℤ)) N₁).filter (· ≠ 0) with hS
  set Cs : ℝ := ∑ n ∈ S, |Cf n| with hCs
  set η' : ℝ := min η (1 / 2) with hη'
  have hη'0 : 0 < η' := lt_min hη (by norm_num)
  have hCs0 : 0 ≤ Cs := Finset.sum_nonneg fun n _ => abs_nonneg _
  set Kc : ℝ := C₀ + Cs * (1 + (N₁ : ℝ) ^ 2) + 2 * |Ch| with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  set Wt : ℝ := ∑' n : ℤ, modeWeight n with hWt
  have hWt0 : 0 ≤ Wt := tsum_nonneg fun n => (modeWeight_pos n).le
  set K : ℝ := 2 * (Kc * Wt) with hK
  have hK0 : 0 ≤ K := by positivity
  -- the choice of τ₂
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧ τ < min d.ε (min ah a₀) ∧
      (∀ n ∈ S, τ < af n) ∧ C₁ * τ < 1 ∧ K * (C₁ * τ) ^ η' < 1 := by
    have hmin : 0 < min d.ε (min ah a₀) := lt_min hv.width (lt_min hah.1 ha₀.1)
    have hg : Continuous fun τ : ℝ => K * (C₁ * τ) ^ η' :=
      continuous_const.mul ((Real.continuous_rpow_const hη'0.le).comp
        (continuous_const.mul continuous_id))
    have hg0 : (fun τ : ℝ => K * (C₁ * τ) ^ η') 0 = 0 := by
      simp [Real.zero_rpow hη'0.ne']
    have hl : Continuous fun τ : ℝ => C₁ * τ := continuous_const.mul continuous_id
    have e1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioi 0 := self_mem_nhdsWithin
    have e2 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Ioo 0 (min d.ε (min ah a₀)) := Ioo_mem_nhdsGT hmin
    have e3 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ n ∈ S, τ < af n := by
      refine (Filter.eventually_all_finset S).2 fun n hn => ?_
      have hn0 : n ≠ 0 := (Finset.mem_filter.1 hn).2
      exact mem_of_superset (Ioo_mem_nhdsGT (hf n hn0).1.1) fun τ hτ => hτ.2
    have e4 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), C₁ * τ < 1 :=
      ((hl.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const (by simp)
    have e5 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), K * (C₁ * τ) ^ η' < 1 :=
      ((hg.tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (by simp [Real.zero_rpow hη'0.ne'])
    filter_upwards [e1, e2, e3, e4, e5] with τ h1 h2 h3 h4 h5
    exact ⟨h1, h2.2, h3, h4, h5⟩
  obtain ⟨τ₂, hτ₂0, hτ₂m, hτ₂f, hτ₂1, hτ₂K⟩ := hev.exists
  have hτ₂ε : τ₂ ≤ d.ε := hτ₂m.le.trans (min_le_left _ _)
  have hτ₂h : τ₂ ≤ ah := hτ₂m.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτ₂a : τ₂ ≤ a₀ := hτ₂m.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hτ₂mem : τ₂ ∈ Ioc 0 d.ε := ⟨hτ₂0, hτ₂ε⟩
  -- bounds on F below τ₂
  have hFle : ∀ τ ∈ Ioc 0 τ₂, d.F τ ≤ C₁ * τ₂ := fun τ hτ => by
    have := hF1 τ ⟨hτ.1, hτ.2.trans hτ₂ε⟩
    rw [pow_one] at this
    exact this.trans (mul_le_mul_of_nonneg_left hτ.2 hC₁.le)
  -- the key estimate on the level τ
  have hkey : ∀ τ ∈ Ioc 0 τ₂, ∀ μ φ : ℝ,
      ‖d.departure (d.χ (τ, μ, φ))‖ ≤ K * d.F τ ^ (1 + η') := by
    intro τ hτ μ φ
    have hτε : τ ∈ Ioc 0 d.ε := ⟨hτ.1, hτ.2.trans hτ₂ε⟩
    set F := d.F τ with hFdef
    have hF0 : 0 ≤ F := F_nonneg hv hτε
    have hF1' : F ≤ 1 := (hFle τ hτ).trans hτ₂1.le
    have hx : d.χ (τ, μ, φ) ∈ d.slab τ := mem_slab_level hτ.1.le
    have hpow : ∀ a : ℝ, 1 + η' ≤ a → F ^ a ≤ F ^ (1 + η') := fun a ha =>
      Real.rpow_le_rpow_of_exponent_ge' hF0 hF1' (by positivity) ha
    have hP0 : 0 ≤ F ^ (1 + η') := Real.rpow_nonneg hF0 _
    have h32 : F ^ ((3 : ℝ) / 2) ≤ F ^ (1 + η') :=
      hpow _ (by have := min_le_right η (1 / 2); linarith)
    have hb : ∀ i n, ‖azimuthalMode d.o d.e d.departure (d.χ (τ, μ, φ)) i n‖ ≤
        Kc * F ^ (1 + η') * modeWeight n := by
      intro i n
      by_cases hn0 : n = 0
      · subst hn0
        rw [modeWeight_zero, mul_one]
        calc ‖azimuthalMode d.o d.e d.departure (d.χ (τ, μ, φ)) i 0‖
            ≤ ‖d.rotatingMean (d.χ (τ, μ, φ))‖ := norm_azimuthalMode_zero_le hv hτε.2 hx i
          _ ≤ C₀ * F ^ (2 - 1 / 2) := hM τ ⟨hτ.1, hτ.2.trans hτ₂a⟩ _ hx
          _ ≤ C₀ * F ^ (1 + η') := by
              refine mul_le_mul_of_nonneg_left (hpow _ ?_) hC₀.le
              have := min_le_right η (1 / 2); linarith
          _ ≤ Kc * F ^ (1 + η') := by
              refine mul_le_mul_of_nonneg_right ?_ hP0
              have : 0 ≤ Cs * (1 + (N₁ : ℝ) ^ 2) := by positivity
              linarith [abs_nonneg Ch]
      by_cases hnN : |n| ≤ N₁
      · have hnS : n ∈ S := by
          rw [hS, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨abs_le.1 hnN, hn0⟩
        have hw : 1 ≤ (1 + (N₁ : ℝ) ^ 2) * modeWeight n := by
          have := le_modeWeight_of_abs_le hnN
          rw [div_le_iff₀' (by positivity)] at this
          exact this
        have hCn : |Cf n| ≤ Cs := Finset.single_le_sum (f := fun n => |Cf n|)
          (fun n _ => abs_nonneg _) hnS
        calc ‖azimuthalMode d.o d.e d.departure (d.χ (τ, μ, φ)) i n‖
            ≤ Cf n * τ ^ (0 : ℕ) * F ^ ((3 : ℝ) / 2) :=
              (hf n hn0).2 τ ⟨hτ.1, hτ.2.trans (hτ₂f n hnS).le⟩ _ hx i
          _ ≤ |Cf n| * F ^ (1 + η') := by
              rw [pow_zero, mul_one]
              exact mul_le_mul (le_abs_self _) h32 (Real.rpow_nonneg hF0 _) (abs_nonneg _)
          _ ≤ Cs * ((1 + (N₁ : ℝ) ^ 2) * modeWeight n) * F ^ (1 + η') := by
              refine mul_le_mul_of_nonneg_right ?_ hP0
              nlinarith
          _ ≤ Kc * F ^ (1 + η') * modeWeight n := by
              have : Cs * (1 + (N₁ : ℝ) ^ 2) ≤ Kc := by linarith [abs_nonneg Ch]
              have hm := (modeWeight_pos n).le
              calc Cs * ((1 + (N₁ : ℝ) ^ 2) * modeWeight n) * F ^ (1 + η')
                  = (Cs * (1 + (N₁ : ℝ) ^ 2)) * F ^ (1 + η') * modeWeight n := by ring
                _ ≤ Kc * F ^ (1 + η') * modeWeight n := by gcongr
      · have hnN' : (N₁ : ℝ) ≤ |(n : ℝ)| := by
          have : (N₁ : ℤ) ≤ |n| := (not_le.1 hnN).le
          exact_mod_cast this
        have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
        have hexp : κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ) ≤ -2 := by
          push_cast
          linarith [Nat.le_ceil κ]
        have hnpow : |(n : ℝ)| ^ (κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ)) ≤ 2 * modeWeight n := by
          refine (Real.rpow_le_rpow_of_exponent_le hn1 hexp).trans ?_
          refine le_trans (le_of_eq ?_) (inv_sq_le_two_modeWeight hn0)
          rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, one_div]
        have hFη : F ^ (1 + η) ≤ F ^ (1 + η') := hpow _ (by linarith [min_le_left η (1 / 2)])
        calc ‖azimuthalMode d.o d.e d.departure (d.χ (τ, μ, φ)) i n‖
            ≤ Ch * |(n : ℝ)| ^ (κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ)) * F ^ (1 + η) :=
              hHb τ ⟨hτ.1, hτ.2.trans hτ₂h⟩ μ φ i n hn0 hnN'
          _ ≤ |Ch| * (2 * modeWeight n) * F ^ (1 + η') := by
              have h1 : 0 ≤ |(n : ℝ)| ^ (κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ)) := by positivity
              have h2 : 0 ≤ F ^ (1 + η) := Real.rpow_nonneg hF0 _
              calc Ch * |(n : ℝ)| ^ (κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ)) * F ^ (1 + η)
                  ≤ |Ch| * |(n : ℝ)| ^ (κ - ((⌈κ⌉₊ + 2 : ℕ) : ℝ)) * F ^ (1 + η) := by
                    gcongr; exact le_abs_self _
                _ ≤ |Ch| * (2 * modeWeight n) * F ^ (1 + η') := by
                    have : 0 ≤ |Ch| * (2 * modeWeight n) := by
                      have := (modeWeight_pos n).le; positivity
                    gcongr
          _ ≤ Kc * F ^ (1 + η') * modeWeight n := by
              have : 2 * |Ch| ≤ Kc := by
                have : 0 ≤ Cs * (1 + (N₁ : ℝ) ^ 2) := by positivity
                linarith
              have hm := (modeWeight_pos n).le
              calc |Ch| * (2 * modeWeight n) * F ^ (1 + η')
                  = (2 * |Ch|) * F ^ (1 + η') * modeWeight n := by ring
                _ ≤ Kc * F ^ (1 + η') * modeWeight n := by gcongr
    have := norm_departure_le_of_modes hv hτε.2 hx hb
    calc ‖d.departure (d.χ (τ, μ, φ))‖ ≤ 2 * (Kc * F ^ (1 + η') * Wt) := this
      _ = K * F ^ (1 + η') := by rw [hK]; ring
  -- the maximum on the slab τ₂ and the conclusion
  refine ⟨τ₂, hτ₂mem, ?_⟩
  have hF0 : 0 ≤ d.F τ₂ := F_nonneg hv hτ₂mem
  refine le_antisymm ?_ hF0
  by_contra hpos
  push Not at hpos
  obtain ⟨y, ⟨u, hu, rfl⟩, hyF⟩ := (hv.maximum τ₂ hτ₂mem).1
  obtain ⟨r, μ, φ⟩ := u
  have hr : r ∈ Icc 0 τ₂ := hu.1
  rcases hr.1.eq_or_lt with hr0 | hr0
  · -- the maximum on the join: the departure there is below `C₁ τ` for every small τ
    subst hr0
    have hsmall : ∀ τ ∈ Ioc 0 τ₂, d.F τ₂ ≤ C₁ * τ := fun τ hτ => by
      have hτε : τ ∈ Ioc 0 d.ε := ⟨hτ.1, hτ.2.trans hτ₂ε⟩
      rw [← hyF]
      refine (norm_le_F hv hτε (mem_slab_level le_rfl |> slab_mono hτ.1.le)).trans ?_
      simpa using hF1 τ hτε
    set τ := min τ₂ (d.F τ₂ / (2 * C₁))
    have hτ : τ ∈ Ioc 0 τ₂ := ⟨lt_min hτ₂0 (by positivity), min_le_left _ _⟩
    have h1 := hsmall τ hτ
    have h2 : C₁ * τ ≤ d.F τ₂ / 2 := by
      calc C₁ * τ ≤ C₁ * (d.F τ₂ / (2 * C₁)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₁.le
        _ = d.F τ₂ / 2 := by field_simp
    linarith
  · -- the maximum on the level r > 0
    have hrε : r ∈ Ioc 0 d.ε := ⟨hr0, hr.2.trans hτ₂ε⟩
    have hFr : d.F r = d.F τ₂ := by
      refine le_antisymm (F_mono hv hrε hτ₂mem hr.2) ?_
      rw [← hyF]
      exact norm_le_F hv hrε (mem_slab_level hr0.le)
    have hk := hkey r ⟨hr0, hr.2⟩ μ φ
    have hyF' : ‖d.departure (d.χ (r, μ, φ))‖ = d.F τ₂ := hyF
    rw [hyF', hFr] at hk
    have hsplit : d.F τ₂ ^ (1 + η') = d.F τ₂ * d.F τ₂ ^ η' := by
      rw [Real.rpow_add hpos, Real.rpow_one]
    rw [hsplit] at hk
    have h1 : 1 ≤ K * d.F τ₂ ^ η' := by
      have : d.F τ₂ * 1 ≤ d.F τ₂ * (K * d.F τ₂ ^ η') := by linarith
      exact le_of_mul_le_mul_left this hpos
    have h2 : d.F τ₂ ^ η' ≤ (C₁ * τ₂) ^ η' :=
      Real.rpow_le_rpow hF0 (hFle τ₂ ⟨hτ₂0, le_rfl⟩) hη'0.le
    have h3 : K * d.F τ₂ ^ η' ≤ K * (C₁ * τ₂) ^ η' := mul_le_mul_of_nonneg_left h2 hK0
    linarith

end QS.FlatCollar

end
