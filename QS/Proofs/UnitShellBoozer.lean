module

public import QS.Proofs.UnitShellChart
public import QS.Proofs.UnitShellEquilibrium
public import QS.Defs.LeafAngles
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! The Boozer poloidal angle of the unit shell (`UnitShell.Valid.boozer`), a 2-D
statement about the flux coordinates `Y`: on each level the poloidal angle is the normalized
primitive `θ = 2π ∫₀^m h / ∮ h` of `h = κ(Y_m) ρ²/|∇ψ|²`, its inverse `m = μ (t, θ)` is smooth in
both variables by the inverse function theorem applied to `(t, m) ↦ (t, θ)`, and the toroidal
shift `ν = c θ + ∫₀^μ A κ(Y_m)/|∇ψ|²` with `c = -(2π)⁻¹ ∮ A κ(Y_m)/|∇ψ|²` is periodic. -/

@[expose] public section

namespace QS.UnitShell

open Filter Topology
open scoped ContDiff

noncomputable section

/-- `⟨B, lift w φ⟩` at the point `lift y φ`, for a meridian vector `w`. -/
def kappa (S : UnitShell) (y w : ℝ × ℝ) : ℝ := (dz S.ψ y * w.1 - dρ S.ψ y * w.2) / y.1

/-- The primitive `∫₀^m f (t, s) ds` at `x = (t, m)`. -/
def prim (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := ∫ s in (0 : ℝ)..x.2, f (x.1, s)

end

namespace Boozer

variable {U : Set ℝ} {L : ℝ} {f : ℝ × ℝ → ℝ}

theorem prim_eq (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    prim f x = x.2 * ∫ u in (0 : ℝ)..1, f (x.1, x.2 * u) := by
  have := intervalIntegral.smul_integral_comp_mul_left (fun s => f (x.1, s)) x.2
    (a := 0) (b := 1)
  simp only [mul_zero, mul_one, smul_eq_mul] at this
  rw [prim, this]

theorem contDiffOn_prim (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) :
    ContDiffOn ℝ ∞ (prim f) (U ×ˢ Set.univ) := by
  have e : prim f = fun x => x.2 * ∫ u in (0 : ℝ)..1, f (x.1, x.2 * u) := funext (prim_eq f)
  rw [e]
  refine contDiffOn_snd.mul ?_
  apply ContDiffOn.parametric_intervalIntegral (hU.prod isOpen_univ)
  exact hf.comp ((contDiff_fst.fst).prodMk (contDiff_fst.snd.mul contDiff_snd)).contDiffOn
    (fun z hz => ⟨hz.1.1, trivial⟩)

theorem continuous_slice (hf : ContDiffOn ℝ ∞ f (U ×ˢ Set.univ)) {t : ℝ} (ht : t ∈ U) :
    Continuous fun s => f (t, s) :=
  hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht, trivial⟩)

theorem hasDerivAt_prim {t : ℝ} (hc : Continuous fun s => f (t, s)) (m : ℝ) :
    HasDerivAt (fun m => prim f (t, m)) (f (t, m)) m :=
  (hc.integral_hasStrictDerivAt 0 m).hasDerivAt

theorem prim_add {t : ℝ} (hc : Continuous fun s => f (t, s))
    (hp : ∀ s, f (t, s + L) = f (t, s)) (m : ℝ) :
    prim f (t, m + L) = prim f (t, m) + prim f (t, L) := by
  simp only [prim]
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  congr 1
  have hper : Function.Periodic (fun s => f (t, s)) L := hp
  simpa using hper.intervalIntegral_add_eq m 0

/-- A continuous nonvanishing function has the sign of its integral over a positive interval. -/
theorem mul_integral_pos {H : ℝ → ℝ} (hc : Continuous H) (hne : ∀ s, H s ≠ 0) (hL : 0 < L)
    (m : ℝ) : 0 < H m * ∫ s in (0 : ℝ)..L, H s := by
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.intervalIntegral_pos_of_pos_on
    ((continuous_const.mul hc).intervalIntegrable _ _) (fun s _ => ?_) hL
  by_contra hle
  push_neg at hle
  have h0 : (0 : ℝ) ∈ Set.uIcc (H m) (H s) := by
    rw [Set.mem_uIcc]
    rcases lt_or_gt_of_ne (hne m) with h | h
    · left
      exact ⟨h.le, by nlinarith⟩
    · right
      exact ⟨by nlinarith, h.le⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_uIcc hc.continuousOn h0
  exact hne x hx

/-- **Monotone reparametrization.** For a smooth `L`-periodic nonvanishing `h`, the inverse
`μ (t, ·)` of the normalized primitive `θ = 2π ∫₀^m h(t, ·) / ∮ h(t, ·)` is smooth in both
variables, a bijection on each level, shifts by `L` per `2π`, and has `∂_θ μ = β / h`. -/
theorem reparam (hU : IsOpen U) (hL : 0 < L) {h : ℝ × ℝ → ℝ}
    (hh : ContDiffOn ℝ ∞ h (U ×ˢ Set.univ)) (hper : ∀ t ∈ U, ∀ s, h (t, s + L) = h (t, s))
    (hne : ∀ t ∈ U, ∀ s, h (t, s) ≠ 0) :
    ∃ μ : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ μ (U ×ˢ Set.univ) ∧ ∀ t ∈ U,
      (∀ θ (k : ℤ), μ (t, θ + k * (2 * Real.pi)) = μ (t, θ) + k * L) ∧
      Function.Bijective (fun θ => μ (t, θ)) ∧
      ∃ β : ℝ, β ≠ 0 ∧ ∀ θ, HasDerivAt (fun θ => μ (t, θ)) (β / h (t, μ (t, θ))) θ := by
  have hO : IsOpen (U ×ˢ (Set.univ : Set ℝ)) := hU.prod isOpen_univ
  set I : ℝ → ℝ := fun t => prim h (t, L) with hIdef
  set Θ : ℝ × ℝ → ℝ := fun x => 2 * Real.pi * prim h x / I x.1 with hΘdef
  have hc : ∀ t ∈ U, Continuous fun s => h (t, s) := fun t ht => continuous_slice hh ht
  have hI : ∀ t ∈ U, ∀ m, 0 < h (t, m) * I t := fun t ht m =>
    mul_integral_pos (hc t ht) (hne t ht) hL m
  have hI0 : ∀ t ∈ U, I t ≠ 0 := fun t ht h0 => by
    have := hI t ht 0
    rw [h0, mul_zero] at this
    exact lt_irrefl _ this
  have hΘd : ∀ t ∈ U, ∀ m, HasDerivAt (fun m => Θ (t, m)) (2 * Real.pi * h (t, m) / I t) m :=
    fun t ht m => ((hasDerivAt_prim (hc t ht) m).const_mul (2 * Real.pi)).div_const (I t)
  have hΘpos : ∀ t ∈ U, ∀ m, 0 < 2 * Real.pi * h (t, m) / I t := fun t ht m => by
    rw [mul_div_assoc]
    exact mul_pos (by positivity) (div_pos_iff.mpr (mul_pos_iff.mp (hI t ht m)))
  have hmono : ∀ t ∈ U, StrictMono fun m => Θ (t, m) := fun t ht =>
    strictMono_of_hasDerivAt_pos (hΘd t ht) (hΘpos t ht)
  have hinj : ∀ t ∈ U, Function.Injective fun m => Θ (t, m) := fun t ht => (hmono t ht).injective
  have hshift : ∀ t ∈ U, ∀ m, Θ (t, m + L) = Θ (t, m) + 2 * Real.pi := fun t ht m => by
    simp only [hΘdef]
    rw [prim_add (hc t ht) (hper t ht) m]
    have := hI0 t ht
    field_simp
    rfl
  have hshiftk : ∀ t ∈ U, ∀ m (k : ℤ), Θ (t, m + k * L) = Θ (t, m) + k * (2 * Real.pi) :=
    fun t ht m k => by
    have hp : Function.Periodic (fun m => Θ (t, m) - 2 * Real.pi / L * m) L := fun m => by
      simp only
      rw [hshift t ht m]
      field_simp
      ring
    have := hp.int_mul k m
    have e : Θ (t, m + k * L) - 2 * Real.pi / L * (m + k * L) =
        Θ (t, m) - 2 * Real.pi / L * m := this
    field_simp at e
    apply mul_left_cancel₀ hL.ne'
    linear_combination e
  have hΘ0 : ∀ t, Θ (t, 0) = 0 := fun t => by
    show 2 * Real.pi * prim h (t, 0) / I t = 0
    simp [prim]
  have hcontΘ : ∀ t ∈ U, Continuous fun m => Θ (t, m) := fun t ht =>
    continuous_iff_continuousAt.mpr fun m => (hΘd t ht m).continuousAt
  have hsurj : ∀ t ∈ U, Function.Surjective fun m => Θ (t, m) := fun t ht θ => by
    set k := ⌊θ / (2 * Real.pi)⌋
    have hpi : 0 < 2 * Real.pi := by positivity
    have h1 : (k : ℝ) * (2 * Real.pi) ≤ θ := by
      have := Int.floor_le (θ / (2 * Real.pi))
      rwa [le_div_iff₀ hpi] at this
    have h2 : θ ≤ ((k : ℝ) + 1) * (2 * Real.pi) := by
      have := Int.lt_floor_add_one (θ / (2 * Real.pi))
      rw [div_lt_iff₀ hpi] at this
      exact this.le
    have ea := hshiftk t ht 0 k
    have eb := hshiftk t ht 0 (k + 1)
    rw [hΘ0, zero_add, zero_add] at ea eb
    push_cast at eb
    have hab : (k : ℝ) * L ≤ ((k : ℝ) + 1) * L := by nlinarith
    obtain ⟨m, -, hm⟩ := intermediate_value_Icc hab (hcontΘ t ht).continuousOn
      (show θ ∈ Set.Icc _ _ by rw [ea, eb]; exact ⟨h1, h2⟩)
    exact ⟨m, hm⟩
  -- the inverse
  set μ : ℝ × ℝ → ℝ := fun x => Classical.epsilon fun m => Θ (x.1, m) = x.2 with hμdef
  have hΘμ : ∀ t ∈ U, ∀ θ, Θ (t, μ (t, θ)) = θ := fun t ht θ =>
    Classical.epsilon_spec (p := fun m => Θ (t, m) = θ) (hsurj t ht θ)
  have hμΘ : ∀ t ∈ U, ∀ m, μ (t, Θ (t, m)) = m := fun t ht m =>
    hinj t ht (hΘμ t ht (Θ (t, m)))
  -- smoothness of `Θ` and of the inverse
  have hIs : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => I x.1) (U ×ˢ Set.univ) :=
    (contDiffOn_prim hU hh).comp (contDiff_fst.prodMk contDiff_const).contDiffOn
      (fun x hx => ⟨hx.1, trivial⟩)
  have hΘs : ContDiffOn ℝ ∞ Θ (U ×ˢ Set.univ) :=
    (contDiffOn_const.mul (contDiffOn_prim hU hh)).div hIs (fun x hx => hI0 x.1 hx.1)
  have hμs : ContDiffOn ℝ ∞ μ (U ×ˢ Set.univ) := by
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    set a : ℝ × ℝ := (x.1, μ x) with ha
    have haU : a ∈ U ×ˢ (Set.univ : Set ℝ) := ⟨hx.1, trivial⟩
    set Φ : ℝ × ℝ → ℝ × ℝ := fun y => (y.1, Θ y) with hΦdef
    have hΦa : Φ a = x := by
      simp only [hΦdef, ha]
      exact Prod.ext rfl (hΘμ x.1 hx.1 x.2)
    have hΘa : ContDiffAt ℝ ∞ Θ a := hΘs.contDiffAt (hO.mem_nhds haU)
    have hΦc : ContDiffAt ℝ ∞ Φ a := contDiffAt_fst.prodMk hΘa
    have hΘf : HasFDerivAt Θ (fderiv ℝ Θ a) a := (hΘa.differentiableAt (by simp)).hasFDerivAt
    set T : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ Θ a) with hT
    have hΦf : HasFDerivAt Φ T a := hasFDerivAt_fst.prodMk hΘf
    have hT01 : fderiv ℝ Θ a (0, 1) = 2 * Real.pi * h a / I a.1 := by
      have cY : HasDerivAt (fun m : ℝ => ((a.1, m) : ℝ × ℝ)) (0, 1) a.2 :=
        (hasDerivAt_const a.2 a.1).prodMk (hasDerivAt_id a.2)
      exact (hΘf.comp_hasDerivAt a.2 cY).unique (hΘd a.1 hx.1 a.2)
    have hTinj : Function.Injective T := by
      refine (injective_iff_map_eq_zero T).mpr fun v hv => ?_
      have h1 : v.1 = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ Θ a v = 0 := congrArg Prod.snd hv
      have hv' : v = v.2 • ((0 : ℝ), (1 : ℝ)) := Prod.ext (by simp [h1]) (by simp)
      rw [hv', map_smul, hT01, smul_eq_mul] at h2
      have hpos := hΘpos a.1 hx.1 a.2
      have h2' : v.2 = 0 := by
        rcases mul_eq_zero.mp h2 with h | h
        · exact h
        · exact absurd h hpos.ne'
      exact Prod.ext h1 h2'
    have hTsurj : Function.Surjective T :=
      (LinearMap.injective_iff_surjective (f := (T : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)))).mp hTinj
    set T' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.ofBijective T
      (LinearMap.ker_eq_bot.mpr hTinj) (LinearMap.range_eq_top.mpr hTsurj) with hT'
    have hΦf' : HasFDerivAt Φ (T' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) a := by
      rw [hT', ContinuousLinearEquiv.coe_ofBijective]
      exact hΦf
    have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hstrict := hΦc.hasStrictFDerivAt hΦf' hn
    set g := hΦc.localInverse hΦf' hn with hg
    have hgs : ContDiffAt ℝ ∞ g (Φ a) := hΦc.to_localInverse hΦf' hn
    have hright : ∀ᶠ y in 𝓝 (Φ a), Φ (g y) = y := hstrict.eventually_right_inverse
    have hga : g (Φ a) = a := hΦc.localInverse_apply_image hΦf' hn
    have hgU : ∀ᶠ y in 𝓝 (Φ a), g y ∈ U ×ˢ (Set.univ : Set ℝ) :=
      hgs.continuousAt.preimage_mem_nhds (by rw [hga]; exact hO.mem_nhds haU)
    have hyU : ∀ᶠ y in 𝓝 (Φ a), y ∈ U ×ˢ (Set.univ : Set ℝ) := by
      rw [hΦa]; exact hO.mem_nhds hx
    have heq : (fun y => (g y).2) =ᶠ[𝓝 (Φ a)] μ := by
      filter_upwards [hright, hgU, hyU] with y h1 h2 h3
      have h1' : ((g y).1, Θ (g y)) = y := h1
      have e1 : (g y).1 = y.1 := (Prod.ext_iff.mp h1').1
      have e2 : Θ (g y) = y.2 := (Prod.ext_iff.mp h1').2
      have : g y = (y.1, (g y).2) := Prod.ext e1 rfl
      rw [this] at e2
      calc (g y).2 = μ (y.1, Θ (y.1, (g y).2)) := (hμΘ y.1 h3.1 _).symm
        _ = μ y := by rw [e2]
    have := (contDiffAt_snd.comp (Φ a) hgs).congr_of_eventuallyEq heq.symm
    rwa [hΦa] at this
  refine ⟨μ, hμs, fun t ht => ⟨?_, ⟨?_, ?_⟩, ?_⟩⟩
  · intro θ k
    apply hinj t ht
    simp only
    rw [hshiftk t ht, hΘμ t ht, hΘμ t ht]
  · intro θ θ' e
    have := congrArg (fun m => Θ (t, m)) e
    simpa only [hΘμ t ht] using this
  · intro m
    exact ⟨Θ (t, m), hμΘ t ht m⟩
  · refine ⟨I t / (2 * Real.pi), div_ne_zero (hI0 t ht) (by positivity), fun θ => ?_⟩
    have hμd : HasDerivAt (fun θ => μ (t, θ)) (deriv (fun θ => μ (t, θ)) θ) θ := by
      have hca : ContDiffAt ℝ ∞ μ (t, θ) := hμs.contDiffAt (hO.mem_nhds ⟨ht, trivial⟩)
      have cY : HasDerivAt (fun m : ℝ => ((t, m) : ℝ × ℝ)) (0, 1) θ :=
        (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
      exact ((hca.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ cY).differentiableAt
        |>.hasDerivAt
    have hcomp := (hΘd t ht (μ (t, θ))).comp θ hμd
    have hid : HasDerivAt ((fun m => Θ (t, m)) ∘ fun θ => μ (t, θ)) 1 θ := by
      have e : ((fun m => Θ (t, m)) ∘ fun θ => μ (t, θ)) = id :=
        funext fun θ => hΘμ t ht θ
      rw [e]
      exact hasDerivAt_id θ
    have e := hcomp.unique hid
    have hne' := hne t ht (μ (t, θ))
    have hI' := hI0 t ht
    convert hμd using 1
    rw [div_div, div_eq_iff (mul_ne_zero (by positivity) hne')]
    field_simp at e
    linear_combination (-1 : ℝ) * e

end Boozer

noncomputable section

/-- The tangent `∂_m Y` of the level curves. -/
def Ym (S : UnitShell) (x : ℝ × ℝ) : ℝ × ℝ := fderiv ℝ S.Y x (0, 1)

/-- `κ(Y_m)`. -/
def km (S : UnitShell) (x : ℝ × ℝ) : ℝ := S.kappa (S.Y x) (Ym S x)

/-- The angle density `κ(Y_m) ρ²/|∇ψ|² = κ(Y_m)(|∇ψ|² + A²)/|∇ψ|²`. -/
def hB (S : UnitShell) (x : ℝ × ℝ) : ℝ :=
  km S x * (S.gradSq (S.Y x) + S.A x.1 ^ 2) / S.gradSq (S.Y x)

/-- The shift density `A κ(Y_m)/|∇ψ|²`. -/
def eB (S : UnitShell) (x : ℝ × ℝ) : ℝ := S.A x.1 * km S x / S.gradSq (S.Y x)

end

variable {S : UnitShell}

theorem fderiv_snd_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F}
    {t θ : ℝ} (hf : DifferentiableAt ℝ f (t, θ)) :
    fderiv ℝ f (t, θ) (0, 1) = deriv (fun θ => f (t, θ)) θ := by
  have cY : HasDerivAt (fun m : ℝ => ((t, m) : ℝ × ℝ)) (0, 1) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  exact ((hf.hasFDerivAt.comp_hasDerivAt θ cY).deriv).symm

theorem kappa_smul (y w : ℝ × ℝ) (c : ℝ) : S.kappa y (c • w) = c * S.kappa y w := by
  simp only [kappa, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem isOpen_strip : IsOpen S.strip := isOpen_Ioo.prod isOpen_univ

theorem Y_mem_D {x : ℝ × ℝ} (hx : x ∈ S.strip) : S.Y x ∈ S.D := ⟨x, hx, rfl⟩

theorem Valid.contDiffOn_Ym (hS : S.Valid) : ContDiffOn ℝ ∞ (Ym S) S.strip :=
  (hS.smooth_Y.fderiv_of_isOpen isOpen_strip (by simp)).clm_apply contDiffOn_const

theorem Valid.gradSq_pos (hS : S.Valid) {x : ℝ × ℝ} (hx : x ∈ S.strip) :
    0 < S.gradSq (S.Y x) :=
  lt_of_le_of_ne (by simp only [gradSq]; positivity) (hS.regular _ (Y_mem_D hx)).symm

theorem Valid.contDiffOn_km (hS : S.Valid) : ContDiffOn ℝ ∞ (km S) S.strip := by
  have P : ∀ v, ContDiffOn ℝ ∞ (fun x => fderiv ℝ S.ψ (S.Y x) v) S.strip := fun v =>
    (hS.contDiffOn_partial v).comp hS.smooth_Y (fun x hx => Y_mem_D hx)
  have hY := hS.contDiffOn_Ym
  exact (((P (0, 1)).mul (contDiff_fst.comp_contDiffOn hY)).sub
    ((P (1, 0)).mul (contDiff_snd.comp_contDiffOn hY))).div
    (contDiff_fst.comp_contDiffOn hS.smooth_Y) (fun x hx => (hS.radius _ (Y_mem_D hx)).ne')

theorem Valid.contDiffOn_gradSq (hS : S.Valid) :
    ContDiffOn ℝ ∞ (fun x => S.gradSq (S.Y x)) S.strip := by
  have P : ∀ v, ContDiffOn ℝ ∞ (fun x => fderiv ℝ S.ψ (S.Y x) v) S.strip := fun v =>
    (hS.contDiffOn_partial v).comp hS.smooth_Y (fun x hx => Y_mem_D hx)
  exact ((P (1, 0)).pow 2).add ((P (0, 1)).pow 2)

theorem Valid.contDiffOn_A (hS : S.Valid) : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => S.A x.1) S.strip :=
  hS.smooth_A.comp contDiffOn_fst (fun x hx => hx.1)

theorem Valid.contDiffOn_hB (hS : S.Valid) : ContDiffOn ℝ ∞ (hB S) S.strip :=
  (hS.contDiffOn_km.mul (hS.contDiffOn_gradSq.add (hS.contDiffOn_A.pow 2))).div
    hS.contDiffOn_gradSq (fun x hx => (hS.gradSq_pos hx).ne')

theorem Valid.contDiffOn_eB (hS : S.Valid) : ContDiffOn ℝ ∞ (eB S) S.strip :=
  (hS.contDiffOn_A.mul hS.contDiffOn_km).div hS.contDiffOn_gradSq
    (fun x hx => (hS.gradSq_pos hx).ne')

theorem Valid.km_ne (hS : S.Valid) {x : ℝ × ℝ} (hx : x ∈ S.strip) : km S x ≠ 0 := by
  intro hk
  have hρ := hS.radius _ (Y_mem_D hx)
  have hG := hS.regular _ (Y_mem_D hx)
  have horth := hS.orth (r := x.1) (m := x.2) hx.1
  have himm := hS.immersed x.1 hx.1 x.2
  simp only [km, kappa, Ym, gradSq] at hk hG
  have hnum := (div_eq_zero_iff.mp hk).resolve_right hρ.ne'
  set g1 := dρ S.ψ (S.Y x)
  set g2 := dz S.ψ (S.Y x)
  set w := fderiv ℝ S.Y x (0, 1)
  have e1 : (g1 ^ 2 + g2 ^ 2) * w.1 = 0 := by linear_combination g1 * horth + g2 * hnum
  have e2 : (g1 ^ 2 + g2 ^ 2) * w.2 = 0 := by linear_combination g2 * horth - g1 * hnum
  exact himm (Prod.ext ((mul_eq_zero.mp e1).resolve_left hG)
    ((mul_eq_zero.mp e2).resolve_left hG))

theorem Valid.hB_ne (hS : S.Valid) {x : ℝ × ℝ} (hx : x ∈ S.strip) : hB S x ≠ 0 := by
  have hG := hS.gradSq_pos hx
  exact div_ne_zero (mul_ne_zero (hS.km_ne hx) (by positivity)) hG.ne'

theorem Valid.Ym_add (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) (s : ℝ) :
    Ym S (t, s + S.L) = Ym S (t, s) := by
  have hd : ∀ s, DifferentiableAt ℝ S.Y (t, s) := fun s =>
    (hS.hasFDerivAt_Y (m := s) ht).differentiableAt
  simp only [Ym]
  rw [fderiv_snd_eq (hd _), fderiv_snd_eq (hd _)]
  have := deriv_comp_add_const (f := fun θ => S.Y (t, θ)) (a := S.L) (x := s)
  rw [← this]
  congr 1
  exact funext fun θ => hS.periodic t θ

theorem Valid.hB_add (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) (s : ℝ) :
    hB S (t, s + S.L) = hB S (t, s) := by
  simp only [hB, km, hS.periodic, hS.Ym_add ht]

theorem Valid.eB_add (hS : S.Valid) {t : ℝ} (ht : t ∈ S.J) (s : ℝ) :
    eB S (t, s + S.L) = eB S (t, s) := by
  simp only [eB, km, hS.periodic, hS.Ym_add ht]

/-- **Boozer poloidal angle and toroidal shift on every level**, smooth in the flux. On the level
`t`, `θ ↦ W (t, θ)` runs once around the meridian curve `m ↦ Y (t, m)` per `2π`, `ν (t, ·)` is
`2π`-periodic, and the two Boozer rows `κ(W_θ) + ν_θ A = b`, `(-A κ(W_θ) + ν_θ |∇ψ|²)/|∇ψ|² = c`
are constant. -/
theorem Valid.boozer (hS : S.Valid) : ∃ (W : ℝ × ℝ → ℝ × ℝ) (ν : ℝ × ℝ → ℝ),
    ContDiffOn ℝ ∞ W S.strip ∧ ContDiffOn ℝ ∞ ν S.strip ∧
    ∀ t ∈ S.J, Set.range (fun θ => W (t, θ)) = Set.range (fun m => S.Y (t, m)) ∧
      (∀ θ θ', W (t, θ) = W (t, θ') ↔ SameAngle θ θ') ∧
      (∀ θ, ν (t, θ + 2 * Real.pi) = ν (t, θ)) ∧
      (∀ θ, fderiv ℝ W (t, θ) (0, 1) ≠ 0) ∧
      ∃ b c : ℝ, ∀ θ,
        S.kappa (W (t, θ)) (fderiv ℝ W (t, θ) (0, 1)) + fderiv ℝ ν (t, θ) (0, 1) * S.A t = b ∧
        (-(S.A t * S.kappa (W (t, θ)) (fderiv ℝ W (t, θ) (0, 1))) +
          fderiv ℝ ν (t, θ) (0, 1) * S.gradSq (W (t, θ))) / S.gradSq (W (t, θ)) = c := by
  obtain ⟨μ, hμs, hμ⟩ := Boozer.reparam (U := S.J) isOpen_Ioo hS.length hS.contDiffOn_hB
    (fun t ht s => hS.hB_add ht s) (fun t ht s => hS.hB_ne ⟨ht, trivial⟩)
  have heBs := hS.contDiffOn_eB
  have hPe : ContDiffOn ℝ ∞ (prim (eB S)) S.strip := Boozer.contDiffOn_prim isOpen_Ioo heBs
  set c : ℝ → ℝ := fun t => -prim (eB S) (t, S.L) / (2 * Real.pi) with hc
  set W : ℝ × ℝ → ℝ × ℝ := fun x => S.Y (x.1, μ x) with hW
  set ν : ℝ × ℝ → ℝ := fun x => c x.1 * x.2 + prim (eB S) (x.1, μ x) with hν
  have hin : ∀ x ∈ S.strip, (x.1, μ x) ∈ S.strip := fun x hx => ⟨hx.1, trivial⟩
  have hWs : ContDiffOn ℝ ∞ W S.strip :=
    hS.smooth_Y.comp (contDiffOn_fst.prodMk hμs) hin
  have hcs : ContDiffOn ℝ ∞ (fun x : ℝ × ℝ => c x.1) S.strip :=
    (hPe.comp (f := fun x : ℝ × ℝ => (x.1, S.L)) (s := S.strip)
      (contDiff_fst.prodMk contDiff_const).contDiffOn
      (fun x hx => show (x.1, S.L) ∈ S.strip from ⟨hx.1, trivial⟩)).neg.div_const _
  have hνs : ContDiffOn ℝ ∞ ν S.strip :=
    (hcs.mul contDiffOn_snd).add (hPe.comp (contDiffOn_fst.prodMk hμs) hin)
  refine ⟨W, ν, hWs, hνs, fun t ht => ?_⟩
  obtain ⟨hshift, ⟨hinj, hsurj⟩, β, hβ, hμd⟩ := hμ t ht
  have hx : ∀ θ, ((t, θ) : ℝ × ℝ) ∈ S.strip := fun θ => ⟨ht, trivial⟩
  -- the two partial derivatives
  have hWf : ∀ θ, fderiv ℝ W (t, θ) (0, 1) =
      (β / hB S (t, μ (t, θ))) • Ym S (t, μ (t, θ)) := fun θ => by
    have hd : DifferentiableAt ℝ W (t, θ) :=
      (hWs.contDiffAt (isOpen_strip.mem_nhds (hx θ))).differentiableAt (by simp)
    have h1 := (hS.hasFDerivAt_Y (m := μ (t, θ)) ht).comp_hasDerivAt θ
      ((hasDerivAt_const θ t).prodMk (hμd θ))
    have e : ((0 : ℝ), β / hB S (t, μ (t, θ))) = (β / hB S (t, μ (t, θ))) • ((0 : ℝ), (1 : ℝ)) := by
      simp
    rw [e, map_smul] at h1
    rw [fderiv_snd_eq hd]
    exact h1.deriv
  have hνf : ∀ θ, fderiv ℝ ν (t, θ) (0, 1) =
      c t + eB S (t, μ (t, θ)) * (β / hB S (t, μ (t, θ))) := fun θ => by
    have hd : DifferentiableAt ℝ ν (t, θ) :=
      (hνs.contDiffAt (isOpen_strip.mem_nhds (hx θ))).differentiableAt (by simp)
    have h1 := ((hasDerivAt_id θ).const_mul (c t)).add
      ((Boozer.hasDerivAt_prim (Boozer.continuous_slice heBs ht) (μ (t, θ))).comp θ (hμd θ))
    rw [fderiv_snd_eq hd]
    rw [mul_one] at h1
    exact h1.deriv
  have hμ1 : ∀ θ, μ (t, θ + 2 * Real.pi) = μ (t, θ) + S.L := fun θ => by
    simpa using hshift θ 1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨θ, rfl⟩
      exact ⟨μ (t, θ), rfl⟩
    · rintro ⟨m, rfl⟩
      obtain ⟨θ, hθ⟩ := hsurj m
      refine ⟨θ, ?_⟩
      show S.Y (t, μ (t, θ)) = S.Y (t, m)
      rw [show μ (t, θ) = m from hθ]
  · intro θ θ'
    show S.Y (t, μ (t, θ)) = S.Y (t, μ (t, θ')) ↔ ∃ k : ℤ, θ - θ' = (k : ℝ) * (2 * Real.pi)
    constructor
    · intro e
      obtain ⟨i, hi⟩ := hS.embedded t ht _ _ e
      refine ⟨i, ?_⟩
      have e2 : μ (t, θ) = μ (t, θ' + i * (2 * Real.pi)) := by rw [hshift]; linarith
      have e3 : θ = θ' + i * (2 * Real.pi) := hinj e2
      linarith
    · rintro ⟨k, hk⟩
      have e : θ = θ' + k * (2 * Real.pi) := by linarith
      rw [e, hshift]
      have hp : Function.Periodic (fun m => S.Y (t, m)) S.L := fun m => hS.periodic t m
      exact hp.int_mul k (μ (t, θ'))
  · intro θ
    show c t * (θ + 2 * Real.pi) + prim (eB S) (t, μ (t, θ + 2 * Real.pi)) =
      c t * θ + prim (eB S) (t, μ (t, θ))
    rw [hμ1, Boozer.prim_add (Boozer.continuous_slice heBs ht) (fun s => hS.eB_add ht s)]
    simp only [hc]
    field_simp
    ring
  · intro θ
    rw [hWf]
    exact smul_ne_zero (div_ne_zero hβ (hS.hB_ne (hx _))) (hS.immersed t ht _)
  · refine ⟨β + S.A t * c t, c t, fun θ => ?_⟩
    rw [hWf, hνf, kappa_smul]
    have hk := hS.km_ne (hx (μ (t, θ)))
    have hG := hS.gradSq_pos (hx (μ (t, θ)))
    have hWe : W (t, θ) = S.Y (t, μ (t, θ)) := rfl
    rw [hWe]
    have ek : S.kappa (S.Y (t, μ (t, θ))) (Ym S (t, μ (t, θ))) = km S (t, μ (t, θ)) := rfl
    have eh : hB S (t, μ (t, θ)) = km S (t, μ (t, θ)) *
        (S.gradSq (S.Y (t, μ (t, θ))) + S.A t ^ 2) / S.gradSq (S.Y (t, μ (t, θ))) := rfl
    have ee : eB S (t, μ (t, θ)) = S.A t * km S (t, μ (t, θ)) /
        S.gradSq (S.Y (t, μ (t, θ))) := rfl
    rw [ek, eh, ee]
    set k := km S (t, μ (t, θ))
    set G := S.gradSq (S.Y (t, μ (t, θ)))
    set A := S.A t
    have hGA : 0 < G + A ^ 2 := by positivity
    constructor
    · field_simp
      ring
    · field_simp
      ring

end QS.UnitShell
