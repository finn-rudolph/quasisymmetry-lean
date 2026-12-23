module

public import QS.Proofs.CircularVacuumOneField
public import QS.Defs.AngularAction
import QS.Lib.Vector3
import QS.Proofs.FillingExampleAngles
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The join `t = 0` of the pairing-one collar and the thin collar.

* `P_initial`: on the circle `∂_θY = (-sin θ, cos θ)`, and `∂ₜY = k (cos θ, sin θ)` with
  `k = a/ρ₀ = 1/√(ρ₀² - 1)`.
* `join_time_deriv`: `∂ₜ |B|² = rJ θ` on the join, with `rJ = -2k/a² - 2k cos θ/ρ₀³`;
  `rJ 0 ≠ rJ π`.
* `strength_deriv_join`: `d|B|² = rJ · d lab` on the join; `strength_join`: `|B|² = 1` there.
* `exists_collar`: a thin collar on which `|∂_θY| > 0` and `Y` is injective modulo `2π`. -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real FillingExample Filter Topology
open scoped ContDiff

noncomputable section

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

theorem hasDerivAt_Y_slice (h : IsPairingOneSolution δ Y) {t θ : ℝ}
    (ht : t ∈ Set.Ioo (-δ) δ) :
    HasDerivAt (fun θ' => Y (t, θ')) (fderiv ℝ Y (t, θ) (0, 1)) θ := by
  have hd : DifferentiableAt ℝ Y (t, θ) :=
    (h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht, trivial⟩)).differentiableAt
      (by simp)
  have hl : HasDerivAt (fun r : ℝ => (t, r)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ t).prodMk (hasDerivAt_id θ)
  exact hd.hasFDerivAt.comp_hasDerivAt θ hl

/-- `∂_θY = (-sin θ, cos θ)` on the circle. -/
theorem P_initial (h : IsPairingOneSolution δ Y) (u : ℝ × ℝ) :
    P Y (0, u) = (-sin u.1, cos u.1) := by
  have h1 := hasDerivAt_Y_slice h (t := 0) (θ := u.1) ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have e : (fun θ' => Y (0, θ')) = fun θ' => (3 + cos θ', sin θ') := funext h.initial
  rw [e] at h1
  have h2 : HasDerivAt (fun θ' : ℝ => (3 + cos θ', sin θ')) (-sin u.1, cos u.1) u.1 :=
    ((hasDerivAt_cos u.1).const_add 3).prodMk (hasDerivAt_sin u.1)
  exact h1.unique h2

/-- `k = a/ρ₀`, the normal speed factor on the circle. -/
def kn (θ : ℝ) : ℝ := pairingOneCoef θ / (3 + cos θ)

theorem kn_pos (θ : ℝ) : 0 < kn θ := div_pos (coef_pos θ) (by linarith [neg_one_le_cos θ])

theorem kn_eq (θ : ℝ) : kn θ = (root θ)⁻¹ := by
  have h1 : (0 : ℝ) < 3 + cos θ := by linarith [neg_one_le_cos θ]
  have h2 := (root_pos θ).ne'
  simp only [kn, coef_eq, rho0]
  field_simp

/-- `DY = (∂ₜY, ∂_θY)` on the circle, with `∂ₜY = k (cos θ, sin θ)`. -/
theorem fderivY_initial (h : IsPairingOneSolution δ Y) (a : ℝ) (w : ℝ × ℝ) :
    fderiv ℝ Y (0, a) w = (w.1 * (kn a * cos a) - w.2 * sin a,
      w.1 * (kn a * sin a) + w.2 * cos a) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have hP : fderiv ℝ Y (0, a) (0, 1) = (-sin a, cos a) := P_initial h (a, 0)
  have hT := h.equation 0 h0 a
  rw [hP, h.initial a] at hT
  have hw : w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, hT, hP]
  ext <;> simp [kn] <;> ring

theorem fderivY_initial_injective (h : IsPairingOneSolution δ Y) (a : ℝ) :
    Function.Injective (fderiv ℝ Y (0, a)) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  rw [fderivY_initial h a] at hw
  have hρ := kn_pos a
  have h1 := congrArg Prod.fst hw
  have h2 := congrArg Prod.snd hw
  simp only [Prod.fst_zero, Prod.snd_zero] at h1 h2
  have e1 : w.1 * kn a = 0 := by
    linear_combination cos a * h1 + sin a * h2 - (w.1 * kn a) * sin_sq_add_cos_sq a
  have e2 : w.2 = 0 := by
    linear_combination -sin a * h1 + cos a * h2 - w.2 * sin_sq_add_cos_sq a
  have e1' : w.1 = 0 := by
    rcases mul_eq_zero.1 e1 with e | e
    · exact e
    · exact absurd e hρ.ne'
  exact Prod.ext e1' e2

/-- `Y` is injective near each point of the circle. -/
theorem locally_injective (h : IsPairingOneSolution δ Y) (a : ℝ) :
    ∃ u ∈ 𝓝 ((0 : ℝ), a), Set.InjOn Y u := by
  have hYc : ContDiffAt ℝ ∞ Y ((0 : ℝ), a) :=
    h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨neg_lt_zero.2 h.pos, h.pos⟩, trivial⟩)
  have hinj := fderivY_initial_injective h a
  let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ Y ((0 : ℝ), a) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        hinj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt Y (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) ((0 : ℝ), a) := by
    have e : (L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = fderiv ℝ Y ((0 : ℝ), a) := by
      ext <;> rfl
    rw [e]
    exact (hYc.differentiableAt (by simp)).hasFDerivAt
  let Φ := hYc.toOpenPartialHomeomorph Y hd (by simp)
  exact ⟨Φ.source, Φ.open_source.mem_nhds (hYc.mem_toOpenPartialHomeomorph_source _ _),
    Φ.injOn⟩

/-- Near two points of the circle, equal images force the same time and the same angle. -/
theorem eventually_rel (h : IsPairingOneSolution δ Y) (a b : ℝ) :
    ∀ᶠ z in 𝓝 ((((0 : ℝ), a), ((0 : ℝ), b)) : (ℝ × ℝ) × (ℝ × ℝ)),
      Y z.1 = Y z.2 → z.1.1 = z.2.1 ∧ SameAngle z.1.2 z.2.2 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have hstrip : IsOpen (Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  by_cases hab : SameAngle a b
  · obtain ⟨k, hk⟩ := hab
    obtain ⟨u, hu, hinj⟩ := locally_injective h a
    set sh : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + (k : ℝ) * (2 * π)) with hsh_def
    have hsc : ContinuousAt sh ((0 : ℝ), b) :=
      (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousAt
    have e : sh ((0 : ℝ), b) = ((0 : ℝ), a) := by
      simp only [hsh_def, Prod.mk.injEq, true_and]; linarith
    have hu' : sh ⁻¹' u ∈ 𝓝 ((0 : ℝ), b) := hsc.preimage_mem_nhds (by rw [e]; exact hu)
    have hS : Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 ((0 : ℝ), b) :=
      hstrip.mem_nhds ⟨h0, trivial⟩
    filter_upwards [prod_mem_nhds hu (Filter.inter_mem hu' hS)] with z hz ez
    have e2 : Y (sh z.2) = Y z.2 :=
      Y_sameAngle h hz.2.2.1 ⟨k, by ring⟩
    have hzz := hinj hz.1 hz.2.1 (ez.trans e2.symm)
    have p1 := congrArg Prod.fst hzz
    have p2 := congrArg Prod.snd hzz
    simp only [hsh_def] at p1 p2
    exact ⟨p1, k, by linarith⟩
  · have hne : Y ((0 : ℝ), a) ≠ Y ((0 : ℝ), b) := by
      rw [h.initial, h.initial]
      intro e
      apply hab
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp only at e1 e2
      exact sameAngle_iff.2 ⟨by linarith, e2⟩
    have hYa : ContinuousAt Y ((0 : ℝ), a) :=
      (h.smooth.continuousOn.continuousAt (hstrip.mem_nhds ⟨h0, trivial⟩))
    have hYb : ContinuousAt Y ((0 : ℝ), b) :=
      (h.smooth.continuousOn.continuousAt (hstrip.mem_nhds ⟨h0, trivial⟩))
    have hc : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) => (Y z.1, Y z.2))
        (((0 : ℝ), a), ((0 : ℝ), b)) :=
      (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1) hYa continuousAt_fst).prodMk
        (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2) hYb continuousAt_snd)
    filter_upwards [hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds hne)]
      with z hz ez
    exact absurd ez hz

/-- Injectivity modulo `2π` on a neighbourhood of the circle. -/
theorem exists_rel_nhds (h : IsPairingOneSolution δ Y) :
    ∃ O ∈ 𝓝ˢ (({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π)), ∀ p ∈ O, ∀ p' ∈ O,
      Y p = Y p' → p.1 = p'.1 ∧ SameAngle p.2 p'.2 := by
  have hs : IsCompact (({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π)) :=
    isCompact_singleton.prod isCompact_Icc
  have key : ∀ x ∈ (({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π)) ×ˢ (({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π)),
      ∀ᶠ z in 𝓝 x, Y z.1 = Y z.2 → z.1.1 = z.2.1 ∧ SameAngle z.1.2 z.2.2 := by
    rintro ⟨⟨t, a⟩, ⟨t', b⟩⟩ ⟨⟨ht, -⟩, ⟨ht', -⟩⟩
    simp only [Set.mem_singleton_iff] at ht ht'
    subst ht ht'
    exact eventually_rel h a b
  rw [← eventually_nhdsSet_iff_forall, hs.nhdsSet_prod_eq hs] at key
  exact eventually_prod_self_iff.1 key

/-- A thin collar. -/
theorem exists_collar (h : IsPairingOneSolution δ Y) : ∃ ε, IsCollar δ ε Y := by
  obtain ⟨O, hO, hOinj⟩ := exists_rel_nhds h
  obtain ⟨U, hUo, hsU, hUO⟩ := mem_nhdsSet_iff_exists.1 hO
  set nf : ℝ × ℝ → ℝ :=
    fun p => (fderiv ℝ Y p (0, 1)).1 ^ 2 + (fderiv ℝ Y p (0, 1)).2 ^ 2 with hnf
  have hstrip : IsOpen (Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hc : ContinuousOn nf (Set.Ioo (-δ) δ ×ˢ Set.univ) := by
    have hD := h.smooth.continuousOn_fderiv_of_isOpen hstrip (by simp)
    have h1 : ContinuousOn (fun p => fderiv ℝ Y p (0, 1)) (Set.Ioo (-δ) δ ×ˢ Set.univ) :=
      hD.clm_apply continuousOn_const
    exact ((continuous_fst.comp_continuousOn h1).pow 2).add
      ((continuous_snd.comp_continuousOn h1).pow 2)
  have hW := hc.isOpen_inter_preimage hstrip (isOpen_Ioi (a := (0 : ℝ)))
  have hsub : ({0} : Set ℝ) ×ˢ Set.Icc 0 (2 * π) ⊆
      (Set.Ioo (-δ) δ ×ˢ Set.univ ∩ nf ⁻¹' Set.Ioi 0) ∩ U := by
    intro p hp
    refine ⟨⟨⟨?_, trivial⟩, ?_⟩, hsU hp⟩
    · rw [show p.1 = 0 from hp.1]; exact ⟨neg_lt_zero.2 h.pos, h.pos⟩
    · obtain ⟨t, a⟩ := p
      obtain ⟨ht, -⟩ := hp
      simp only [Set.mem_singleton_iff] at ht
      subst ht
      have hP : fderiv ℝ Y (0, a) (0, 1) = (-sin a, cos a) := P_initial h (a, 0)
      show 0 < nf (0, a)
      simp only [hnf, hP]
      nlinarith [sin_sq_add_cos_sq a]
  obtain ⟨U1, W, hU1, -, h0U, hIW, hUW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hW.inter hUo) hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU1 0 (h0U rfl)
  have hmem : ∀ t ∈ Set.Ioo (-ε) ε, t ∈ U1 := fun t ht =>
    hball (by rw [Real.ball_eq_Ioo, zero_sub, zero_add]; exact ht)
  have key : ∀ t ∈ Set.Ioo (-ε) ε, ∀ θ : ℝ, ((t, toIcoMod two_pi_pos 0 θ) : ℝ × ℝ) ∈
      (Set.Ioo (-δ) δ ×ˢ Set.univ ∩ nf ⁻¹' Set.Ioi 0) ∩ U := fun t ht θ =>
    hUW ⟨hmem t ht, hIW ⟨(toIcoMod_mem_Ico two_pi_pos 0 θ).1,
      by linarith [(toIcoMod_mem_Ico two_pi_pos 0 θ).2]⟩⟩
  have hεδ : ε ≤ δ := by
    by_contra hlt
    push Not at hlt
    have := (key δ ⟨by linarith [h.pos], hlt⟩ 0).1.1.1.2
    exact lt_irrefl _ this
  have hsδ : ∀ t ∈ Set.Ioo (-ε) ε, t ∈ Set.Ioo (-δ) δ := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨ε, ⟨hε, hεδ, ?_, ?_⟩⟩
  · intro m hm
    have ht := mem_slab.1 hm
    have e : n2 Y m = nf (m.1, toIcoMod two_pi_pos 0 m.2.1) := by
      simp only [n2, P, hnf]
      rw [fderivY_sameAngle h (hsδ _ ht) (sameAngle_symm (sameAngle_toIcoMod m.2.1))]
    rw [e]
    exact (key m.1 ht m.2.1).1.2
  · intro t ht t' ht' θ θ' e
    have ea : Y (t, θ) = Y (t, toIcoMod two_pi_pos 0 θ) :=
      Y_sameAngle h (hsδ t ht) (sameAngle_symm (sameAngle_toIcoMod θ))
    have eb : Y (t', θ') = Y (t', toIcoMod two_pi_pos 0 θ') :=
      Y_sameAngle h (hsδ t' ht') (sameAngle_symm (sameAngle_toIcoMod θ'))
    have hr := hOinj _ (hUO (key t ht θ).2) _ (hUO (key t' ht' θ').2)
      (ea.symm.trans (e.trans eb))
    refine ⟨hr.1, ?_⟩
    obtain ⟨k1, h1⟩ := sameAngle_toIcoMod θ
    obtain ⟨k2, h2⟩ := hr.2
    obtain ⟨k3, h3⟩ := sameAngle_toIcoMod θ'
    exact ⟨k2 - k1 + k3, by simp only at h2; push_cast; linarith⟩

theorem hasFDerivAt_fderivY_apply (h : IsPairingOneSolution δ Y) {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ)) (w : ℝ × ℝ) :
    HasFDerivAt (fun y => fderiv ℝ Y y w) ((fderiv ℝ (fderiv ℝ Y) q).flip w) q := by
  have hYc : ContDiffAt ℝ ∞ Y q := h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)
  have hd : DifferentiableAt ℝ (fderiv ℝ Y) q :=
    (hYc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have := hd.hasFDerivAt.clm_apply (hasFDerivAt_const w q)
  simpa using this


/-- The derivative of `k = 1/√(ρ₀² - 1)`. -/
def kd (θ : ℝ) : ℝ := -(-(rho0 θ * sin θ) / root θ) / root θ ^ 2

theorem hasDerivAt_kn (θ : ℝ) : HasDerivAt kn (kd θ) θ := by
  have e : kn = fun r => (root r)⁻¹ := funext kn_eq
  rw [e]
  exact (hasDerivAt_root θ).inv (root_pos θ).ne'

/-- `∂ₜ∂_θY = (k' cos θ - k sin θ, k' sin θ + k cos θ)` on the circle. -/
theorem mixed_initial (h : IsPairingOneSolution δ Y) (θ : ℝ) :
    HasDerivAt (fun t => fderiv ℝ Y (t, θ) (0, 1))
      (kd θ * cos θ + kn θ * -sin θ, kd θ * sin θ + kn θ * cos θ) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have hq : ((0 : ℝ), θ) ∈ Set.Ioo (-δ) δ ×ˢ (Set.univ : Set ℝ) := ⟨h0, trivial⟩
  set D2 := fderiv ℝ (fderiv ℝ Y) ((0 : ℝ), θ)
  have hYc : ContDiffAt ℝ 2 Y ((0 : ℝ), θ) :=
    (h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds hq)).of_le
      (WithTop.coe_le_coe.2 le_top)
  have hsym : D2 (1, 0) (0, 1) = D2 (0, 1) (1, 0) :=
    hYc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) _ _
  have hlt : HasDerivAt (fun t : ℝ => ((t, θ) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 θ)
  have hls : HasDerivAt (fun r : ℝ => (((0 : ℝ), r) : ℝ × ℝ)) ((0 : ℝ), (1 : ℝ)) θ :=
    (hasDerivAt_const θ (0 : ℝ)).prodMk (hasDerivAt_id θ)
  have hp := (hasFDerivAt_fderivY_apply h hq (0, 1)).comp_hasDerivAt_of_eq (0 : ℝ) hlt rfl
  have hT := (hasFDerivAt_fderivY_apply h hq (1, 0)).comp_hasDerivAt θ hls
  simp only [ContinuousLinearMap.flip_apply] at hp hT
  rw [hsym] at hp
  have hTe : (fun r => fderiv ℝ Y ((0 : ℝ), r) (1, 0)) =
      fun r => (kn r * cos r, kn r * sin r) := by
    funext r
    rw [fderivY_initial h r]
    simp
  have hx : HasDerivAt (fun r => (kn r * cos r, kn r * sin r))
      (kd θ * cos θ + kn θ * -sin θ, kd θ * sin θ + kn θ * cos θ) θ :=
    ((hasDerivAt_kn θ).mul (hasDerivAt_cos θ)).prodMk ((hasDerivAt_kn θ).mul (hasDerivAt_sin θ))
  have e : D2 (0, 1) (1, 0) = (kd θ * cos θ + kn θ * -sin θ, kd θ * sin θ + kn θ * cos θ) := by
    have hT' : HasDerivAt (fun r => fderiv ℝ Y ((0 : ℝ), r) (1, 0)) (D2 (0, 1) (1, 0)) θ := hT
    rw [hTe] at hT'
    exact hT'.unique hx
  rw [e] at hp
  exact hp

/-- The strength at a chart point. -/
theorem norm_sq_H1 (m : Q) :
    ‖H1 Y m‖ ^ 2 = (ca m ^ 2 * n2 Y m)⁻¹ + (rad Y m ^ 2)⁻¹ := by
  rw [H1, norm_sq_frame]
  have ha := (ca_pos m).ne'
  by_cases hn : n2 Y m = 0
  · have h1 : (P Y m).1 = 0 := by
      simp only [n2] at hn; nlinarith [sq_nonneg (P Y m).1, sq_nonneg (P Y m).2]
    have h2 : (P Y m).2 = 0 := by
      simp only [n2] at hn; nlinarith [sq_nonneg (P Y m).1, sq_nonneg (P Y m).2]
    rw [hn, h1, h2]; simp
  · have e : n2 Y m = (P Y m).1 ^ 2 + (P Y m).2 ^ 2 := rfl
    rw [inv_pow]
    field_simp
    rw [e]; ring

theorem n2_initial (h : IsPairingOneSolution δ Y) (u : ℝ × ℝ) : n2 Y (0, u) = 1 := by
  simp only [n2, P_initial h]
  rw [neg_sq, sin_sq_add_cos_sq]

theorem rad_initial (h : IsPairingOneSolution δ Y) (u : ℝ × ℝ) :
    rad Y (0, u) = 3 + cos u.1 := by
  simp only [rad, h.initial]

/-- `|B|² = 1` on the circle. -/
theorem norm_sq_H1_initial (h : IsPairingOneSolution δ Y) (u : ℝ × ℝ) :
    ‖H1 Y (0, u)‖ ^ 2 = 1 := by
  rw [norm_sq_H1, n2_initial h, rad_initial h]
  have hr := root_pos u.1
  have hsq := root_sq u.1
  have h3 : (0 : ℝ) < 3 + cos u.1 := by linarith [neg_one_le_cos u.1]
  simp only [ca, coef_eq, rho0] at hsq ⊢
  field_simp
  linear_combination hsq

/-- The first label derivative of `|B|²` on the circle. -/
def rJ (θ : ℝ) : ℝ := -2 * kn θ / pairingOneCoef θ ^ 2 - 2 * kn θ * cos θ / (3 + cos θ) ^ 3

/-- `∂ₜ |B|² = rJ θ` on the circle. -/
theorem join_time_deriv (h : IsPairingOneSolution δ Y) (u : ℝ × ℝ) :
    HasDerivAt (fun t => ‖H1 Y (t, u)‖ ^ 2) (rJ u.1) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.2 h.pos, h.pos⟩
  have hp := mixed_initial h u.1
  have h1' := (hasFDerivAt_fst (𝕜 := ℝ) (p := fderiv ℝ Y (0, u.1) (0, 1))).comp_hasDerivAt
    (0 : ℝ) hp
  have h2' := (hasFDerivAt_snd (𝕜 := ℝ) (p := fderiv ℝ Y (0, u.1) (0, 1))).comp_hasDerivAt
    (0 : ℝ) hp
  have h1 : HasDerivAt (fun t => (fderiv ℝ Y (t, u.1) (0, 1)).1)
      (kd u.1 * cos u.1 + kn u.1 * -sin u.1) 0 := h1'
  have h2 : HasDerivAt (fun t => (fderiv ℝ Y (t, u.1) (0, 1)).2)
      (kd u.1 * sin u.1 + kn u.1 * cos u.1) 0 := h2'
  have hP := P_initial h u
  simp only [P] at hP
  have hsc := sin_sq_add_cos_sq u.1
  have hN : HasDerivAt (fun t => n2 Y (t, u)) (2 * kn u.1) 0 := by
    refine ((h1.pow 2).add (h2.pow 2)).congr_deriv ?_
    rw [hP]
    simp only [Nat.cast_ofNat]
    linear_combination (2 * kn u.1) * hsc
  -- the radius
  have hYd : DifferentiableAt ℝ Y ((0 : ℝ), u.1) :=
    (h.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨h0, trivial⟩)).differentiableAt
      (by simp)
  have hlt : HasDerivAt (fun t : ℝ => ((t, u.1) : ℝ × ℝ)) ((1 : ℝ), (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 u.1)
  have hY := hYd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hlt rfl
  have hR : HasDerivAt (fun t => rad Y (t, u)) (kn u.1 * cos u.1) 0 := by
    have h' := (hasFDerivAt_fst (𝕜 := ℝ) (p := Y ((0 : ℝ), u.1))).comp_hasDerivAt (0 : ℝ) hY
    have h'' : HasDerivAt (fun t => rad Y (t, u))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ) (fderiv ℝ Y (0, u.1) (1, 0))) 0 := h'
    refine h''.congr_deriv ?_
    rw [fderivY_initial h u.1]
    simp
  have hN0 : n2 Y (0, u) = 1 := n2_initial h u
  have hR0 : rad Y (0, u) = 3 + cos u.1 := rad_initial h u
  have hc : ca ((0 : ℝ), u) = pairingOneCoef u.1 := rfl
  have hapos := coef_pos u.1
  have h3 : (0 : ℝ) < 3 + cos u.1 := by linarith [neg_one_le_cos u.1]
  have hA : HasDerivAt (fun t => (pairingOneCoef u.1 ^ 2 * n2 Y (t, u))⁻¹)
      (-(pairingOneCoef u.1 ^ 2 * (2 * kn u.1)) / (pairingOneCoef u.1 ^ 2 * n2 Y (0, u)) ^ 2) 0 :=
    (hN.const_mul _).inv (by rw [hN0]; positivity)
  have hB : HasDerivAt (fun t => (rad Y (t, u) ^ 2)⁻¹)
      (-(↑2 * rad Y (0, u) ^ (2 - 1) * (kn u.1 * cos u.1)) / (rad Y (0, u) ^ 2) ^ 2) 0 :=
    (hR.pow 2).inv (by simp only [Pi.pow_apply]; rw [hR0]; positivity)
  have e : (fun t => ‖H1 Y (t, u)‖ ^ 2) =
      fun t => (pairingOneCoef u.1 ^ 2 * n2 Y (t, u))⁻¹ + (rad Y (t, u) ^ 2)⁻¹ := by
    funext t; rw [norm_sq_H1]; rfl
  rw [e]
  refine (hA.add hB).congr_deriv ?_
  rw [hN0, hR0]
  simp only [rJ, Nat.cast_ofNat]
  field_simp
  ring

/-- `rJ` differs at `θ = 0` and `θ = π`. -/
theorem rJ_ne : rJ 0 ≠ rJ π := by
  have e0 : rJ 0 = -(61 / 32) / √15 := by
    have h15 : √((3 + 1 : ℝ) ^ 2 - 1) = √15 := by norm_num
    have hs : (0 : ℝ) < √15 := by positivity
    have hsq : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
    simp only [rJ, kn, coef_eq, rho0, root, cos_zero, h15]
    field_simp
    nlinarith [hsq]
  have eπ : rJ π = -(5 / 4) / √3 := by
    have h3 : √((3 + -1 : ℝ) ^ 2 - 1) = √3 := by norm_num
    have hs : (0 : ℝ) < √3 := by positivity
    have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    simp only [rJ, kn, coef_eq, rho0, root, cos_pi, h3]
    field_simp
    nlinarith [hsq]
  rw [e0, eπ]
  intro heq
  have hs15 : (0 : ℝ) < √15 := by positivity
  have hs3 : (0 : ℝ) < √3 := by positivity
  have h15 : √15 ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp at heq
  have key : (61 * 4 * √3) ^ 2 = (5 * 32 * √15) ^ 2 := by rw [show 61 * 4 * √3 = 5 * 32 * √15 by linarith]
  rw [mul_pow, mul_pow, h3, mul_pow, h15] at key
  norm_num at key

/-- `|B|² = 1` on the join. -/
theorem strength_join (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ leaf (V Y ε) (lab Y ε) 0) : strengthSq (field Y ε) x = 1 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 C.pos, C.pos⟩
  rw [leaf_eq h C h0] at hx
  obtain ⟨u, rfl⟩ := hx
  have hu : ((0, u) : Q) ∈ slab ε := mem_slab.2 h0
  rw [strengthSq, field_G h C hu, norm_sq_H1_initial h u]

/-- The first label derivative of the strength on the join. -/
theorem strength_deriv_join (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y)
    (u : ℝ × ℝ) :
    fderiv ℝ (strengthSq (field Y ε)) (G Y (0, u)) = rJ u.1 • fderiv ℝ (lab Y ε) (G Y (0, u)) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨neg_lt_zero.2 C.pos, C.pos⟩
  have hm : ((0, u) : Q) ∈ slab ε := mem_slab.2 h0
  have hmδ := slab_mono C.le hm
  have hFG : ∀ m' ∈ slab ε, strengthSq (field Y ε) (G Y m') = ‖H1 Y m'‖ ^ 2 := by
    intro m' hm'
    rw [strengthSq, field_G h C hm']
  have hV := V_open h C
  have hx : G Y (0, u) ∈ V Y ε := ⟨_, hm, rfl⟩
  have hFd : DifferentiableAt ℝ (strengthSq (field Y ε)) (G Y (0, u)) := by
    have hB := ((field_smooth h C).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
    exact hB.norm_sq ℝ
  have hGd : DifferentiableAt ℝ (G Y) (0, u) := (contDiffAt_G h hmδ).differentiableAt (by simp)
  have hcomp := hFd.hasFDerivAt.comp ((0, u) : Q) hGd.hasFDerivAt
  have hev : (strengthSq (field Y ε) ∘ G Y) =ᶠ[𝓝 ((0, u) : Q)] fun m' => ‖H1 Y m'‖ ^ 2 := by
    filter_upwards [(isOpen_slab ε).mem_nhds hm] with m' hm'
    exact hFG m' hm'
  have hf := hcomp.congr_of_eventuallyEq hev.symm
  set L := (fderiv ℝ (strengthSq (field Y ε)) (G Y (0, u))).comp (fderiv ℝ (G Y) (0, u))
  have hL1 : L (1, (0, 0)) = rJ u.1 := by
    have hl : HasDerivAt (fun t : ℝ => ((t, u) : Q)) ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 u)
    have := hf.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl
    exact this.unique (join_time_deriv h u)
  have hL2 : ∀ v : ℝ × ℝ, L (0, v) = 0 := by
    intro v
    have hl : HasFDerivAt (fun v : ℝ × ℝ => ((0, v) : Q))
        ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) u :=
      (hasFDerivAt_const 0 u).prodMk (hasFDerivAt_id u)
    have h2 := hf.comp u hl
    have hconst : (fun v : ℝ × ℝ => ‖H1 Y (0, v)‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext v
      exact norm_sq_H1_initial h v
    have h3 : HasFDerivAt (fun v : ℝ × ℝ => ‖H1 Y (0, v)‖ ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) u := by
      rw [hconst]; exact hasFDerivAt_const 1 u
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) (h2.unique h3)
    simpa using this
  have key : ∀ w : Q, fderiv ℝ (strengthSq (field Y ε)) (G Y (0, u)) (dG Y (0, u) w) =
      rJ u.1 * w.1 := by
    intro w
    have e1 : fderiv ℝ (strengthSq (field Y ε)) (G Y (0, u)) (dG Y (0, u) w) = L w := by
      simp [L, fderiv_G_eq h hmδ]
    have hw : w = w.1 • ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) + ((0 : ℝ), w.2) := by ext <;> simp
    rw [e1, hw, map_add, map_smul, hL1, hL2]
    simp [smul_eq_mul, mul_comm]
  ext1 v
  obtain ⟨w, rfl⟩ := dG_surjective h C hm v
  rw [key w, ContinuousLinearMap.smul_apply, (gradient_lab_G h C hm).2 w, smul_eq_mul]

end

end QS.CircularVacuumOne
