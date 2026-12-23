module

public import QS.Defs.QuasisymmetricFilling
public import QS.Lib.SmoothFlowBand
import QS.Lib.Vector3
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The solid-torus step of `InnerFilling` (`statements/InnerFilling.md`): the strict inner
sublevel `U₁ = Γ ∪ {x ∈ U \ Γ | s x < t₁}` is an open solid torus.

We construct a diffeomorphism `U → U₁`.
* `W = ∇s / |∇s|²` on `V = U \ Γ` (`unitField`), with `Ds (W) = 1`.
* Bands `a ≤ s ≤ b` of `V` are compact (`band_compact`, from the enclosure condition), so the
  flows of `±W` exist as long as the label stays in `(0, c)` (`Band.fwd_sol`, `Band.bwd_sol`,
  from `QS.SmoothFlow.exists_solIcc_of_compact`).
* `up : ℝ → ℝ` is `t + (c - t₁) χ(t)`, the identity for `t ≤ t₁/3`, a smooth bijection with
  `up' ≥ 1`, `up t₁ = c`; `dn` is its smooth inverse (`exists_reparam`).
* `down x = Φ₋(s x - dn (s x), x)` moves `x` backwards along `W` to the label `dn (s x)`;
  `upMap y = Φ₊(up (s y) - s y, y)` is its inverse. Both are smooth (`contDiffAt_timeMap`);
  `down` is the identity on `D_{t₁/3}`, hence near `Γ` (extended by the identity on `Γ`).
* `down` is a smooth bijection `U → U₁` with invertible derivative (left inverse `upMap`), so
  `down ∘ F` parametrizes `U₁` for the given parametrization `F` of `U`
  (`isOpenSolidTorus_of_map`). -/

@[expose] public section

namespace QS.InnerSolid

open Set Filter QS.SmoothFlow
open scoped ContDiff Topology

/-! ### Change of parametrization of a solid torus -/

theorem isOpen_solidCover : IsOpen solidCover :=
  isOpen_lt (by fun_prop) continuous_const

/-- A smooth bijection onto `U₁` with invertible derivative carries a solid parametrization. -/
theorem isOpenSolidTorus_of_map {U U₁ : Set E3} (hU : IsOpenSolidTorus U) {G : E3 → E3}
    (hGs : ∀ x ∈ U, ContDiffAt ℝ ∞ G x) (himg : G '' U = U₁) (hinj : InjOn G U)
    (hder : ∀ x ∈ U, Function.Bijective (fderiv ℝ G x)) : IsOpenSolidTorus U₁ := by
  obtain ⟨F, hFs, hFimg, hFd, hFfib⟩ := hU
  have hFU : ∀ u ∈ solidCover, F u ∈ U := fun u hu => hFimg ▸ mem_image_of_mem F hu
  refine ⟨G ∘ F, ?_, ?_, ?_, ?_⟩
  · intro u hu
    exact (hGs (F u) (hFU u hu)).comp_contDiffWithinAt u (hFs u hu)
  · rw [image_comp, hFimg, himg]
  · intro u hu
    have hFdiff : DifferentiableAt ℝ F u :=
      (hFs.contDiffAt (isOpen_solidCover.mem_nhds hu)).differentiableAt (by simp)
    have hGdiff : DifferentiableAt ℝ G (F u) := (hGs _ (hFU u hu)).differentiableAt (by simp)
    rw [fderiv_comp u hGdiff hFdiff, ContinuousLinearMap.coe_comp]
    exact (hder _ (hFU u hu)).comp (hFd u hu)
  · intro u hu v hv
    rw [← hFfib u hu v hv]
    exact hinj.eq_iff (hFU u hu) (hFU v hv)

/-! ### The label reparametrization -/

/-- A smooth increasing bijection of `ℝ`, the identity up to `t₁ / 3`, with `t₁ ↦ c`, and its
smooth inverse. -/
theorem exists_reparam {t₁ c : ℝ} (ht₁ : 0 < t₁) (hc : t₁ < c) :
    ∃ up dn : ℝ → ℝ, ContDiff ℝ ∞ up ∧ ContDiff ℝ ∞ dn ∧ (∀ t, dn (up t) = t) ∧
      (∀ y, up (dn y) = y) ∧ StrictMono up ∧ (∀ t ≤ t₁ / 3, up t = t) ∧ (∀ t, t ≤ up t) ∧
      up t₁ = c := by
  set k := c - t₁ with hkdef
  have hk : 0 < k := by rw [hkdef]; linarith
  have hd : 0 < t₁ / 3 := by positivity
  set χ : ℝ → ℝ := fun t => Real.smoothTransition ((t - t₁ / 3) / (t₁ / 3)) with hχdef
  set up : ℝ → ℝ := fun t => t + k * χ t with hupdef
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hχm : Monotone χ := fun a b hab =>
    Real.smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) hd.le)
  have hups : ContDiff ℝ ∞ up := contDiff_id.add (contDiff_const.mul hχs)
  have hupm : StrictMono up := fun a b hab => by
    have := hχm hab.le
    show a + k * χ a < b + k * χ b
    nlinarith
  have hχ0 : ∀ t ≤ t₁ / 3, χ t = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
  have hχ1 : χ t₁ = 1 := Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hd]; linarith)
  have hle : ∀ t, t ≤ up t := fun t => by
    have h0 : 0 ≤ χ t := Real.smoothTransition.nonneg _
    have := mul_nonneg hk.le h0
    show t ≤ t + k * χ t
    linarith
  have hup' : ∀ t, up t ≤ t + k := fun t => by
    have h1 : χ t ≤ 1 := Real.smoothTransition.le_one _
    have := mul_le_mul_of_nonneg_left h1 hk.le
    show t + k * χ t ≤ t + k
    linarith
  have hsurj : Function.Surjective up :=
    Continuous.surjective hups.continuous (tendsto_atTop_mono hle tendsto_id)
      (tendsto_atBot_mono hup' (tendsto_atBot_add_const_right _ k tendsto_id))
  have hχd : Differentiable ℝ χ := hχs.differentiable (by simp)
  have hder : ∀ t, HasDerivAt up (1 + k * deriv χ t) t := fun t =>
    (hasDerivAt_id' t).add ((hχd t).hasDerivAt.const_mul k)
  have hder0 : ∀ t, 1 + k * deriv χ t ≠ 0 := fun t => by
    have := hχm.deriv_nonneg (x := t)
    have : 0 ≤ k * deriv χ t := mul_nonneg hk.le this
    linarith
  set e := StrictMono.orderIsoOfSurjective up hupm hsurj with he
  have hdns : ContDiff ℝ ∞ (e.symm : ℝ → ℝ) := by
    have := Homeomorph.contDiff_symm_deriv e.toHomeomorph (n := ∞) hder0
      (fun t => by simpa [he] using hder t) (by simpa [he] using hups)
    simpa using this
  refine ⟨up, e.symm, hups, hdns, fun t => e.symm_apply_apply t, fun y => e.apply_symm_apply y,
    hupm, fun t ht => ?_, hle, ?_⟩
  · show t + k * χ t = t
    rw [hχ0 t ht]
    ring
  · show t₁ + k * χ t₁ = c
    rw [hχ1, hkdef]
    ring

/-- The properties of the two label maps used below. -/
structure Reparam (up dn : ℝ → ℝ) (t₁ c : ℝ) : Prop where
  pos : 0 < t₁
  lt : t₁ < c
  up_smooth : ContDiff ℝ ∞ up
  dn_smooth : ContDiff ℝ ∞ dn
  dn_up : ∀ t, dn (up t) = t
  up_dn : ∀ y, up (dn y) = y
  mono : StrictMono up
  near : ∀ t ≤ t₁ / 3, up t = t
  le : ∀ t, t ≤ up t
  up_t₁ : up t₁ = c

namespace Reparam

variable {up dn : ℝ → ℝ} {t₁ c : ℝ} (hR : Reparam up dn t₁ c)
include hR

theorem dn_le (y : ℝ) : dn y ≤ y := by
  have := hR.le (dn y)
  rwa [hR.up_dn] at this

theorem dn_lt_iff {a b : ℝ} : dn a < dn b ↔ a < b := by
  rw [← hR.mono.lt_iff_lt, hR.up_dn, hR.up_dn]

theorem dn_near {y : ℝ} (hy : y ≤ t₁ / 3) : dn y = y := by
  conv_lhs => rw [← hR.near y hy]
  exact hR.dn_up y

theorem dn_range {y : ℝ} (h0 : 0 < y) (hc : y < c) : 0 < dn y ∧ dn y < t₁ := by
  have e0 : dn 0 = 0 := hR.dn_near (by linarith [hR.pos])
  have e1 : dn c = t₁ := by rw [← hR.up_t₁, hR.dn_up]
  constructor
  · rw [← e0]; exact hR.dn_lt_iff.2 h0
  · rw [← e1]; exact hR.dn_lt_iff.2 hc

theorem up_lt {t : ℝ} (ht : t < t₁) : up t < c := hR.up_t₁ ▸ hR.mono ht

end Reparam

/-! ### The band and its unit field -/

/-- The regular region with labels in `(0, c)` and compact bands. -/
structure Band (V : Set E3) (s : E3 → ℝ) (c : ℝ) : Prop where
  isOpen : IsOpen V
  smooth : ContDiffOn ℝ ∞ s V
  regular : ∀ x ∈ V, gradient s x ≠ 0
  range : ∀ x ∈ V, 0 < s x ∧ s x < c
  compact : ∀ a b : ℝ, 0 < a → b < c → IsCompact {y | y ∈ V ∧ a ≤ s y ∧ s y ≤ b}

/-- `∇s / |∇s|²`, along which the label grows at unit rate. -/
noncomputable def unitField (s : E3 → ℝ) (x : E3) : E3 :=
  (‖gradient s x‖ ^ 2)⁻¹ • gradient s x

namespace Band

variable {V : Set E3} {s : E3 → ℝ} {c : ℝ} (hB : Band V s c)
include hB

theorem contDiffOn_field : ContDiffOn ℝ ∞ (unitField s) V := by
  have hg := QS.contDiffOn_gradient hB.smooth hB.isOpen
  intro x hx
  have hga : ContDiffAt ℝ ∞ (gradient s) x := hg.contDiffAt (hB.isOpen.mem_nhds hx)
  have hn : ContDiffAt ℝ ∞ (fun y => ‖gradient s y‖ ^ 2) x := hga.norm_sq ℝ
  exact ((hn.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 (hB.regular x hx)))).smul hga).contDiffWithinAt

theorem c1 {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W V) : ∀ x ∈ V, ContDiffAt ℝ 1 W x := fun _ hx =>
  (hW.contDiffAt (hB.isOpen.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)

theorem hasFDerivAt_label {x : E3} (hx : x ∈ V) : HasFDerivAt s (fderiv ℝ s x) x :=
  ((hB.smooth.contDiffAt (hB.isOpen.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt

theorem fderiv_field {x : E3} (hx : x ∈ V) : fderiv ℝ s x (unitField s x) = 1 := by
  rw [← inner_gradient_left]
  unfold unitField
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  exact inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (hB.regular x hx)))

theorem fwd_sol {x : E3} (hx : x ∈ V) {T : ℝ} (hT : 0 ≤ T) (hTc : s x + T < c) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ IsSolIcc (unitField s) V T γ :=
  exists_solIcc_of_compact hB.isOpen (hB.c1 hB.contDiffOn_field) (f := s)
    (f' := fun y => fderiv ℝ s y) (fun _ hy => hB.hasFDerivAt_label hy)
    (fun _ hy => hB.fderiv_field hy) hx hT (hB.compact _ _ (hB.range x hx).1 hTc)

theorem bwd_sol {x : E3} (hx : x ∈ V) {T : ℝ} (hT : 0 ≤ T) (hTs : T < s x) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ IsSolIcc (-unitField s) V T γ := by
  have hK : {y | y ∈ V ∧ -s x ≤ -s y ∧ -s y ≤ -s x + T} =
      {y | y ∈ V ∧ s x - T ≤ s y ∧ s y ≤ s x} := by
    ext y
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨h1, by linarith, by linarith⟩
  refine exists_solIcc_of_compact hB.isOpen (hB.c1 hB.contDiffOn_field.neg)
    (f := fun y => -s y) (f' := fun y => -fderiv ℝ s y) (fun y hy => (hB.hasFDerivAt_label hy).neg)
    (fun y hy => ?_) hx hT ?_
  · simp [hB.fderiv_field hy]
  · rw [hK]
    exact hB.compact _ _ (by linarith) (hB.range x hx).2

theorem fwd_label {T : ℝ} {γ : ℝ → E3} (hγ : IsSolIcc (unitField s) V T γ) :
    ∀ τ ∈ Icc 0 T, s (γ τ) = s (γ 0) + τ :=
  hγ.first_integral (fun _ hy => hB.hasFDerivAt_label hy) (fun _ hy => hB.fderiv_field hy)

theorem bwd_label {T : ℝ} {γ : ℝ → E3} (hγ : IsSolIcc (-unitField s) V T γ) :
    ∀ τ ∈ Icc 0 T, s (γ τ) = s (γ 0) - τ := by
  intro τ hτ
  have := hγ.first_integral (f := fun y => -s y) (f' := fun y => -fderiv ℝ s y)
    (fun y hy => (hB.hasFDerivAt_label hy).neg) (fun y hy => by simp [hB.fderiv_field hy]) τ hτ
  linarith

end Band

/-! ### The two maps -/

open Classical in
/-- Backwards along `W` to the label `dn (s x)`; the identity off `V`. -/
noncomputable def down (V : Set E3) (s : E3 → ℝ) (dn : ℝ → ℝ) (x : E3) : E3 :=
  if x ∈ V then timeMap (-unitField s) V (s x - dn (s x)) x else x

open Classical in
/-- Forwards along `W` to the label `up (s y)`; the identity off `V`. -/
noncomputable def upMap (V : Set E3) (s : E3 → ℝ) (up : ℝ → ℝ) (y : E3) : E3 :=
  if y ∈ V then timeMap (unitField s) V (up (s y) - s y) y else y

section Maps

variable {V : Set E3} {s : E3 → ℝ} {c t₁ : ℝ} {up dn : ℝ → ℝ}
  (hB : Band V s c) (hR : Reparam up dn t₁ c)
include hB hR

theorem down_eq {x : E3} (hx : x ∈ V) :
    ∃ γ : ℝ → E3, γ 0 = x ∧ IsSolIcc (-unitField s) V (s x - dn (s x)) γ ∧
      down V s dn x = γ (s x - dn (s x)) := by
  have hT : 0 ≤ s x - dn (s x) := sub_nonneg.2 (hR.dn_le _)
  have hpos := hR.dn_range (hB.range x hx).1 (hB.range x hx).2
  obtain ⟨γ, h0, hγ⟩ := hB.bwd_sol hx hT (by linarith)
  refine ⟨γ, h0, hγ, ?_⟩
  rw [down, ite_eq_left hx]
  exact timeMap_eq (hB.c1 hB.contDiffOn_field.neg) hγ hT h0

theorem down_spec {x : E3} (hx : x ∈ V) :
    down V s dn x ∈ V ∧ s (down V s dn x) = dn (s x) := by
  obtain ⟨γ, h0, hγ, he⟩ := down_eq hB hR hx
  have hT : 0 ≤ s x - dn (s x) := sub_nonneg.2 (hR.dn_le _)
  rw [he]
  refine ⟨(hγ _ ⟨hT, le_rfl⟩).2, ?_⟩
  rw [hB.bwd_label hγ _ ⟨hT, le_rfl⟩, h0]
  ring

theorem upMap_eq {y : E3} (hy : y ∈ V) (hyt : s y < t₁) :
    ∃ δ : ℝ → E3, δ 0 = y ∧ IsSolIcc (unitField s) V (up (s y) - s y) δ ∧
      upMap V s up y = δ (up (s y) - s y) := by
  have hT : 0 ≤ up (s y) - s y := sub_nonneg.2 (hR.le _)
  obtain ⟨δ, h0, hδ⟩ := hB.fwd_sol hy hT (by linarith [hR.up_lt hyt])
  refine ⟨δ, h0, hδ, ?_⟩
  rw [upMap, ite_eq_left hy]
  exact timeMap_eq (hB.c1 hB.contDiffOn_field) hδ hT h0

theorem upMap_spec {y : E3} (hy : y ∈ V) (hyt : s y < t₁) :
    upMap V s up y ∈ V ∧ s (upMap V s up y) = up (s y) := by
  obtain ⟨δ, h0, hδ, he⟩ := upMap_eq hB hR hy hyt
  have hT : 0 ≤ up (s y) - s y := sub_nonneg.2 (hR.le _)
  rw [he]
  refine ⟨(hδ _ ⟨hT, le_rfl⟩).2, ?_⟩
  rw [hB.fwd_label hδ _ ⟨hT, le_rfl⟩, h0]
  ring

theorem down_upMap {y : E3} (hy : y ∈ V) (hyt : s y < t₁) :
    down V s dn (upMap V s up y) = y := by
  obtain ⟨δ, h0, hδ, he⟩ := upMap_eq hB hR hy hyt
  obtain ⟨hxV, hxs⟩ := upMap_spec hB hR hy hyt
  set T := up (s y) - s y with hTdef
  have hT : 0 ≤ T := sub_nonneg.2 (hR.le _)
  have htime : s (upMap V s up y) - dn (s (upMap V s up y)) = T := by
    rw [hxs, hR.dn_up]
  rw [down, ite_eq_left hxV, htime]
  have hrev := hδ.reverse
  exact (timeMap_eq (W := -unitField s) (hB.c1 hB.contDiffOn_field.neg) hrev hT
    (by simp [he])).trans (by simp [h0])

theorem upMap_down {x : E3} (hx : x ∈ V) : upMap V s up (down V s dn x) = x := by
  obtain ⟨γ, h0, hγ, he⟩ := down_eq hB hR hx
  obtain ⟨hyV, hys⟩ := down_spec hB hR hx
  set T := s x - dn (s x) with hTdef
  have hT : 0 ≤ T := sub_nonneg.2 (hR.dn_le _)
  have htime : up (s (down V s dn x)) - s (down V s dn x) = T := by
    rw [hys, hR.up_dn]
  rw [upMap, ite_eq_left hyV, htime]
  have hrev := hγ.reverse
  rw [neg_neg] at hrev
  rw [timeMap_eq (hB.c1 hB.contDiffOn_field) hrev hT (by simp [he])]
  simp [h0]

theorem down_near {x : E3} (hx : x ∈ V) (hxs : s x ≤ t₁ / 3) : down V s dn x = x := by
  obtain ⟨γ, h0, hγ, he⟩ := down_eq hB hR hx
  rw [he, hR.dn_near hxs, sub_self, h0]

theorem contDiffAt_down {x : E3} (hx : x ∈ V) : ContDiffAt ℝ ∞ (down V s dn) x := by
  have hev : down V s dn =ᶠ[𝓝 x] fun x => timeMap (-unitField s) V (s x - dn (s x)) x := by
    filter_upwards [hB.isOpen.mem_nhds hx] with y hy
    rw [down, ite_eq_left hy]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  obtain ⟨γ, h0, hγ, -⟩ := down_eq hB hR hx
  have hsa : ContDiffAt ℝ ∞ s x := hB.smooth.contDiffAt (hB.isOpen.mem_nhds hx)
  exact contDiffAt_timeMap hB.isOpen hB.contDiffOn_field.neg
    (T := fun x => s x - dn (s x)) (hsa.sub (hR.dn_smooth.contDiffAt.comp x hsa))
    (Eventually.of_forall fun y => sub_nonneg.2 (hR.dn_le _)) hγ h0

theorem contDiffAt_upMap {y : E3} (hy : y ∈ V) (hyt : s y < t₁) :
    ContDiffAt ℝ ∞ (upMap V s up) y := by
  have hev : upMap V s up =ᶠ[𝓝 y] fun y => timeMap (unitField s) V (up (s y) - s y) y := by
    filter_upwards [hB.isOpen.mem_nhds hy] with z hz
    rw [upMap, ite_eq_left hz]
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  obtain ⟨δ, h0, hδ, -⟩ := upMap_eq hB hR hy hyt
  have hsa : ContDiffAt ℝ ∞ s y := hB.smooth.contDiffAt (hB.isOpen.mem_nhds hy)
  exact contDiffAt_timeMap hB.isOpen hB.contDiffOn_field
    (T := fun y => up (s y) - s y) ((hR.up_smooth.contDiffAt.comp y hsa).sub hsa)
    (Eventually.of_forall fun z => sub_nonneg.2 (hR.le _)) hδ h0

theorem bijective_fderiv_down {x : E3} (hx : x ∈ V) :
    Function.Bijective (fderiv ℝ (down V s dn) x) := by
  obtain ⟨hyV, hys⟩ := down_spec hB hR hx
  have hyt : s (down V s dn x) < t₁ := by
    rw [hys]; exact (hR.dn_range (hB.range x hx).1 (hB.range x hx).2).2
  have hD : HasFDerivAt (down V s dn) (fderiv ℝ (down V s dn) x) x :=
    ((contDiffAt_down hB hR hx).differentiableAt (by simp)).hasFDerivAt
  have hU : HasFDerivAt (upMap V s up) (fderiv ℝ (upMap V s up) (down V s dn x))
      (down V s dn x) :=
    ((contDiffAt_upMap hB hR hyV hyt).differentiableAt (by simp)).hasFDerivAt
  have hcomp := hU.comp x hD
  have heq : upMap V s up ∘ down V s dn =ᶠ[𝓝 x] id := by
    filter_upwards [hB.isOpen.mem_nhds hx] with z hz
    exact upMap_down hB hR hz
  have hid : HasFDerivAt (upMap V s up ∘ down V s dn) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq heq
  have hL := hcomp.unique hid
  have hinj : Function.Injective (fderiv ℝ (down V s dn) x) := by
    intro v w hvw
    have hv := congrArg (fun L : E3 →L[ℝ] E3 => L v) hL
    have hw := congrArg (fun L : E3 →L[ℝ] E3 => L w) hL
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
      ContinuousLinearMap.coe_id', id_eq] at hv hw
    rw [← hv, ← hw, hvw]
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

end Maps

/-! ### The inner solid -/

theorem band_of_filling {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    (hF : IsQuasisymmetricFilling U Γ B p s) {c : ℝ} (hJ : s '' (U \ Γ) = Ioo 0 c)
    (hV : IsOpen (U \ Γ)) : Band (U \ Γ) s c := by
  refine ⟨hV, hF.label.smooth, hF.label.regular, fun x hx => ?_, fun a b ha hb => ?_⟩
  · have : s x ∈ Ioo 0 c := hJ ▸ mem_image_of_mem s hx
    exact this
  · by_cases hab : a ≤ b
    · have hbJ : b ∈ s '' (U \ Γ) := hJ ▸ ⟨by linarith, hb⟩
      have haJ : a / 2 ∈ s '' (U \ Γ) := hJ ▸ ⟨by linarith, by linarith⟩
      set C := inside U Γ s b \ interior (inside U Γ s (a / 2)) with hC
      have hCc : IsCompact C := (hF.label.enclosed b hbJ).1.diff isOpen_interior
      have hCV : C ⊆ U \ Γ := by
        rintro y ⟨hy1 | hy1, hy2⟩
        · exact absurd ((hF.label.enclosed _ haJ).2 hy1) hy2
        · exact hy1.1
      have hcl : IsClosed (C ∩ s ⁻¹' Icc a b) :=
        (hF.label.smooth.continuousOn.mono hCV).preimage_isClosed_of_isClosed hCc.isClosed
          isClosed_Icc
      have he : {y | y ∈ U \ Γ ∧ a ≤ s y ∧ s y ≤ b} = C ∩ s ⁻¹' Icc a b := by
        ext y
        constructor
        · rintro ⟨hy, h1, h2⟩
          refine ⟨⟨Or.inr ⟨hy, h2⟩, fun hint => ?_⟩, h1, h2⟩
          rcases interior_subset hint with h | h
          · exact hy.2 h
          · linarith [h.2]
        · rintro ⟨hyC, h1, h2⟩
          exact ⟨hCV hyC, h1, h2⟩
      rw [he]
      exact hCc.of_isClosed_subset hcl inter_subset_left
    · have : {y | y ∈ U \ Γ ∧ a ≤ s y ∧ s y ≤ b} = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        rintro ⟨-, h1, h2⟩
        exact hab (h1.trans h2)
      rw [this]
      exact isCompact_empty

theorem isOpenSolidTorus_inner {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    (hF : IsQuasisymmetricFilling U Γ B p s) {c : ℝ}
    (hJ : s '' (U \ Γ) = Ioo 0 c) (hV : IsOpen (U \ Γ)) {t₁ : ℝ} (ht₁ : t₁ ∈ Ioo 0 c) :
    IsOpenSolidTorus (Γ ∪ {x ∈ U \ Γ | s x < t₁}) := by
  have hB := band_of_filling hF hJ hV
  obtain ⟨up, dn, h1, h2, h3, h4, h5, h6, h7, h8⟩ := exists_reparam ht₁.1 ht₁.2
  have hR : Reparam up dn t₁ c := ⟨ht₁.1, ht₁.2, h1, h2, h3, h4, h5, h6, h7, h8⟩
  set G := down (U \ Γ) s dn with hG
  have hGΓ : ∀ x ∈ Γ, G x = x := fun x hx => by
    rw [hG, down, ite_eq_right fun h => h.2 hx]
  have hthird : t₁ / 3 ∈ s '' (U \ Γ) := hJ ▸ ⟨by linarith [ht₁.1], by linarith [ht₁.1, ht₁.2]⟩
  have hnear : ∀ x ∈ Γ, G =ᶠ[𝓝 x] id := by
    intro x hx
    filter_upwards [isOpen_interior.mem_nhds ((hF.label.enclosed _ hthird).2 hx)] with y hy
    rcases interior_subset hy with h | h
    · exact hGΓ y h
    · exact down_near hB hR h.1 h.2
  refine isOpenSolidTorus_of_map hF.solid (G := G) ?_ ?_ ?_ ?_
  · intro x hxU
    by_cases hxΓ : x ∈ Γ
    · exact contDiffAt_id.congr_of_eventuallyEq (hnear x hxΓ)
    · exact contDiffAt_down hB hR ⟨hxU, hxΓ⟩
  · ext y
    constructor
    · rintro ⟨x, hxU, rfl⟩
      by_cases hxΓ : x ∈ Γ
      · left
        rw [hGΓ x hxΓ]
        exact hxΓ
      · right
        have hxV : x ∈ U \ Γ := ⟨hxU, hxΓ⟩
        obtain ⟨hy1, hy2⟩ := down_spec hB hR hxV
        refine ⟨hy1, ?_⟩
        rw [hy2]
        exact (hR.dn_range (hB.range x hxV).1 (hB.range x hxV).2).2
    · rintro (hy | ⟨hyV, hyt⟩)
      · exact ⟨y, hF.axis.1 hy, hGΓ y hy⟩
      · exact ⟨upMap (U \ Γ) s up y, (upMap_spec hB hR hyV hyt).1.1, down_upMap hB hR hyV hyt⟩
  · intro x hx x' hx' hxx'
    by_cases hxΓ : x ∈ Γ <;> by_cases hx'Γ : x' ∈ Γ
    · rwa [hGΓ x hxΓ, hGΓ x' hx'Γ] at hxx'
    · exfalso
      rw [hGΓ x hxΓ, hG] at hxx'
      exact (down_spec hB hR ⟨hx', hx'Γ⟩).1.2 (by rw [← hxx']; exact hxΓ)
    · exfalso
      rw [hGΓ x' hx'Γ, hG] at hxx'
      exact (down_spec hB hR ⟨hx, hxΓ⟩).1.2 (by rw [hxx']; exact hx'Γ)
    · rw [← upMap_down hB hR ⟨hx, hxΓ⟩, ← upMap_down hB hR ⟨hx', hx'Γ⟩]
      exact congrArg _ hxx'
  · intro x hxU
    by_cases hxΓ : x ∈ Γ
    · rw [(hnear x hxΓ).fderiv_eq, fderiv_id]
      exact Function.bijective_id
    · exact bijective_fderiv_down hB hR ⟨hxU, hxΓ⟩

end QS.InnerSolid
