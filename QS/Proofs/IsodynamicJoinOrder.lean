module

public import QS.Defs.IsodynamicReference
public import QS.Defs.FamilyTranslation
public import QS.Proofs.IsodynamicJoinGlue
import QS.Proofs.IsodynamicJoinInputs
public import QS.Proofs.IsodynamicJoinLabelJet
public import QS.Proofs.IsodynamicJoinFlat
public import QS.Proofs.JointBoozerFamily
public import QS.Proofs.ZeroJoinMeridianCalculus
public import QS.Lib.Vector3
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The transfer of a finite flux order from the family time to the
normal of the averaged reference.

Write `Y = uncurry X` for the joint family and pull the reference normal back to the family
variables `(t, u)`: `X ∘ Y = DY (κ, β₁, β₂)`, so
`(X h) ∘ Y = κ ∂ₜ(h ∘ Y) + β₁ ∂₁(h ∘ Y) + β₂ ∂₂(h ∘ Y)` (`pull`). Since `s ∘ Y = t`,
`κ = (X s) ∘ Y`; by `action.speed`, `X_flux` and the jets of `Ψ`, `κ · a(t) = 1 + φ ∘ Y` with
`φ` flat on the joining leaf, so the `t`-jets of `κ` at `t₀` do not depend on `u` and
`κ(t₀, ·) = a(t₀)⁻¹`. On `U`, `Λ = ‖B_*‖²`, and `B - B_*` is flat on the leaf, so `Λ ∘ Y` and
`|B|² ∘ Y` have the same `t`-jets at `t₀`. The triangular induction `QS.LabelJet.leading` then
gives the exact order `j = n₀`, the least failed flux order. -/

public section

namespace QS.IsoJoin

open Set Filter Topology Function
open scoped ContDiff
open QS.LabelJet QS.FlatJet QS.JointBoozer

/-! ## Generic: the family differential -/

section Family

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3}

theorem family_inverse_apply (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) (v : E3) :
    fderiv ℝ (uncurry X) (t, u) ((fderiv ℝ (uncurry X) (t, u)).inverse v) = v := by
  rw [← fderivEquiv_coe hF hD hX ht u, ContinuousLinearMap.inverse_equiv]
  simp

theorem family_label (hF : FrameHyp V B s) (hD : IsOpen D) (hX : IsJointFamily V B s D X)
    {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) (w : ℝ × (ℝ × ℝ)) :
    fderiv ℝ s (uncurry X (t, u)) (fderiv ℝ (uncurry X) (t, u) w) = w.1 := by
  set F := uncurry X
  have hFd : DifferentiableAt ℝ F (t, u) :=
    (family_contDiffAt hD hX ht u).differentiableAt (by simp)
  have hmem := chart_mem (hX.chart t ht) u
  have hsd : DifferentiableAt ℝ s (F (t, u)) :=
    (hF.contDiffAt_label hmem.1).differentiableAt (by simp)
  have hloc : s ∘ F =ᶠ[𝓝 (t, u)] Prod.fst := by
    filter_upwards [prod_mem_nhds (hD.mem_nhds ht) (univ_mem : Set.univ ∈ 𝓝 u)] with q hq
    exact (chart_mem (hX.chart q.1 hq.1) q.2).2
  have hcomp := (hsd.hasFDerivAt.comp (t, u) hFd.hasFDerivAt).congr_of_eventuallyEq hloc.symm
  have hfst := hcomp.unique (hasFDerivAt_fst)
  have := congrArg (fun L => L w) hfst
  simpa using this

theorem family_inverse_smooth (hF : FrameHyp V B s) (hD : IsOpen D)
    (hX : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D) (u : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun q => (fderiv ℝ (uncurry X) q).inverse) (t, u) := by
  have hO : IsOpen (D ×ˢ (univ : Set (ℝ × ℝ))) := hD.prod isOpen_univ
  have hd : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (uncurry X) q) (t, u) :=
    (hX.smooth.fderiv_of_isOpen hO (m := ∞) (by simp)).contDiffAt
      (hO.mem_nhds ⟨ht, trivial⟩)
  have hi : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (fderiv ℝ (uncurry X) (t, u)) := by
    rw [← fderivEquiv_coe hF hD hX ht u]
    exact contDiffAt_map_inverse _
  exact hi.comp (t, u) hd

end Family

/-! ## Generic: pull-back of a directional derivative -/

theorem pull {Y : ℝ × (ℝ × ℝ) → E3} {h : E3 → ℝ} {q : ℝ × (ℝ × ℝ)}
    (hY : DifferentiableAt ℝ Y q) (hh : DifferentiableAt ℝ h (Y q)) (w : ℝ × (ℝ × ℝ)) :
    fderiv ℝ h (Y q) (fderiv ℝ Y q w) =
      w.1 * dt (h ∘ Y) q + w.2.1 * du (1, 0) (h ∘ Y) q + w.2.2 * du (0, 1) (h ∘ Y) q := by
  have hc : fderiv ℝ (h ∘ Y) q = (fderiv ℝ h (Y q)).comp (fderiv ℝ Y q) := fderiv_comp q hh hY
  have hw : w = w.1 • ((1, 0) : ℝ × (ℝ × ℝ)) + w.2.1 • ((0, (1, 0)) : ℝ × (ℝ × ℝ)) +
      w.2.2 • ((0, (0, 1)) : ℝ × (ℝ × ℝ)) := by
    obtain ⟨a, b, c⟩ := w
    ext <;> simp
  simp only [dt, du, hc, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [hw]
  simp only [map_add, map_smul, smul_eq_mul]

theorem smooth_along_iterate {U : Set E3} (hU : IsOpen U) {W : E3 → E3}
    (hW : ContDiffOn ℝ ∞ W U) {h : E3 → ℝ} (hh : ContDiffOn ℝ ∞ h U) :
    ∀ i : ℕ, ContDiffOn ℝ ∞ ((along W)^[i] h) U := by
  intro i
  induction i with
  | zero => exact hh
  | succ i ih =>
    rw [iterate_succ']
    exact (ih.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply hW

/-! ## The reference on `U` -/

variable {d : IsoJoin} {α : ℝ → ℝ} {U : Set E3}

theorem lambda_eq (reg : (ref d α).Regular U) {y : E3} (hy : y ∈ U) :
    d.Λ α y = ‖d.star α y‖ ^ 2 := by
  have hT := reg.norm_T hy
  have hTR := reg.TR hy
  have hρ := (reg.rho_pos hy).ne'
  show (ref d α).b y ^ 2 * (1 + (ref d α).η y) = ‖(ref d α).b y • (ref d α).P y‖ ^ 2
  have key : (ref d α).η y = (ref d α).pitch y ^ 2 * (ref d α).ρ y ^ 2 := by
    simp only [Meridian.η, Meridian.pitch]
    field_simp
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Meridian.P, norm_add_sq_real, norm_smul,
    inner_smul_right, hTR, hT, key, Real.norm_eq_abs, mul_pow, sq_abs]
  simp only [Meridian.ρ]
  ring

/-- `|B|² - Λ` is flat on the joining leaf. -/
theorem strength_flat (ok : d.Valid) (ha : d.Adapted α U) (jets : d.Jets α) {x : E3}
    (hx : x ∈ d.S) : Flat (strengthSq d.B - d.Λ α) x := by
  have reg := (adapted_ref ok.toCore ha).regular
  have hxU := ha.inside hx
  have hB : ContDiffAt ℝ ∞ d.B x :=
    ok.band.equilibrium.field_smooth.contDiffAt (ok.band.label.isOpen.mem_nhds hx.1)
  have hs : ContDiffAt ℝ ∞ (d.star α) x := reg.smooth_star.contDiffAt (ha.isOpen.mem_nhds hxU)
  have hf := (flat_sub hB hs fun n => (jets x hx n).2).bilinear (innerSL ℝ) (hB.sub hs)
    (hB.add hs)
  refine hf.congr ?_
  filter_upwards [ha.isOpen.mem_nhds hxU] with y hy
  simp only [Pi.sub_apply, strengthSq, lambda_eq reg hy]
  show inner ℝ (d.B y - d.star α y) (d.B y + d.star α y) = ‖d.B y‖ ^ 2 - ‖d.star α y‖ ^ 2
  rw [inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm (d.B y) (d.star α y)]
  ring

/-- The flux defect `φ = (Ψ - ψ̄)' X`, flat on the joining leaf. -/
noncomputable def phi (d : IsoJoin) (x : E3) : ℝ := fderiv ℝ (d.Ψ - d.mean) x (d.X x)

theorem phi_flat (ok : d.Valid) (ha : d.Adapted α U) (jets : d.Jets α) {x : E3}
    (hx : x ∈ d.S) : Flat d.phi x ∧ ContDiffAt ℝ ∞ d.phi x := by
  have reg := (adapted_ref ok.toCore ha).regular
  have hxU := ha.inside hx
  have hΨ : ContDiffAt ℝ ∞ d.Ψ x :=
    ok.action.primitive.smooth.contDiffAt (ok.band.label.isOpen.mem_nhds hx.1)
  have hm : ContDiffAt ℝ ∞ d.mean x := ha.smooth.contDiffAt (ha.isOpen.mem_nhds hxU)
  have hX : ContDiffAt ℝ ∞ d.X x := reg.smooth_X.contDiffAt (ha.isOpen.mem_nhds hxU)
  exact ⟨(flat_sub hΨ hm fun n => (jets x hx n).1).along (hΨ.sub hm) hX,
    ((hΨ.sub hm).fderiv_right (m := ∞) (by simp)).clm_apply hX⟩

/-- `X Ψ = 1 + φ` on `U`. -/
theorem flux_phi (ok : d.Valid) (ha : d.Adapted α U) {y : E3} (hy : y ∈ U) :
    fderiv ℝ d.Ψ y (d.X y) = 1 + d.phi y := by
  have reg := (adapted_ref ok.toCore ha).regular
  have hΨ : DifferentiableAt ℝ d.Ψ y :=
    (ok.action.primitive.smooth.contDiffAt
      (ok.band.label.isOpen.mem_nhds (ha.subset hy))).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ d.mean y :=
    (ha.smooth.contDiffAt (ha.isOpen.mem_nhds hy)).differentiableAt (by simp)
  have h1 : fderiv ℝ d.mean y (d.X y) = 1 := reg.X_flux hy
  rw [phi, fderiv_sub hΨ hm, sub_apply, h1]
  ring

/-- `X Ψ = a(s) X s` on the band. -/
theorem flux_speed (ok : d.Valid) {y : E3} (hy : y ∈ d.V) (v : E3) :
    fderiv ℝ d.Ψ y v = d.a (d.s y) * fderiv ℝ d.s y v := by
  rw [fderiv_eq_inner_gradient, fderiv_eq_inner_gradient, ok.action.speed y hy,
    real_inner_smul_left]

/-! ## The family variables -/

/-- The coefficients of the reference normal in the family frame, `X ∘ Y = DY (frameCoeff)`. -/
noncomputable def frameCoeff (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3) (q : ℝ × (ℝ × ℝ)) :
    ℝ × (ℝ × ℝ) :=
  (fderiv ℝ (uncurry X) q).inverse (d.X (uncurry X q))

/-- The domain of the family variables over `U`. -/
def dom (d : IsoJoin) (X : ℝ → ℝ × ℝ → E3) (U : Set E3) : Set (ℝ × (ℝ × ℝ)) :=
  (d.I ×ˢ univ) ∩ uncurry X ⁻¹' U

/-- The reference derivatives of `Λ` in the family variables. -/
noncomputable def pulled (d : IsoJoin) (α : ℝ → ℝ) (X : ℝ → ℝ × ℝ → E3) (i : ℕ) :
    ℝ × (ℝ × ℝ) → ℝ :=
  (along d.X)^[i] (d.Λ α) ∘ uncurry X

section Main

variable {X : ℝ → ℝ × ℝ → E3}

theorem dom_open (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X) (ha : d.Adapted α U) :
    IsOpen (dom d X U) :=
  fam.smooth.continuousOn.isOpen_inter_preimage (ok.band.label.interval_open.prod isOpen_univ)
    ha.isOpen

theorem dom_line (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X) (ha : d.Adapted α U)
    (u : ℝ × ℝ) : (d.t₀, u) ∈ dom d X U :=
  ⟨⟨ok.mem, trivial⟩, ha.inside (chart_mem (fam.chart _ ok.mem) u)⟩

theorem family_at (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X) {q : ℝ × (ℝ × ℝ)}
    (hq : q ∈ d.I ×ˢ (univ : Set (ℝ × ℝ))) : ContDiffAt ℝ ∞ (uncurry X) q :=
  fam.smooth.contDiffAt ((ok.band.label.interval_open.prod isOpen_univ).mem_nhds hq)

theorem curve_at (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X) (u : ℝ × ℝ) :
    ContDiffAt ℝ ∞ (fun t => X t u) d.t₀ :=
  (family_at ok fam ⟨ok.mem, trivial⟩).comp d.t₀ ((contDiff_id.prodMk contDiff_const).contDiffAt)

theorem frameCoeff_smooth (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ dom d X U) :
    ContDiffAt ℝ ∞ (frameCoeff d X) q := by
  have reg := (adapted_ref ok.toCore ha).regular
  obtain ⟨t, u⟩ := q
  have hXY : ContDiffAt ℝ ∞ (fun q => d.X (uncurry X q)) (t, u) :=
    (reg.smooth_X.contDiffAt (ha.isOpen.mem_nhds hq.2)).comp (t, u) (family_at ok fam hq.1)
  exact (family_inverse_smooth (frameHyp_of_band ok.band) ok.band.label.interval_open fam
    hq.1.1 u).clm_apply hXY

/-- `κ · a(t) = 1 + φ ∘ Y`. -/
theorem kappa_speed (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) {t : ℝ} {u : ℝ × ℝ} (hq : (t, u) ∈ dom d X U) :
    (frameCoeff d X (t, u)).1 * d.a t = 1 + d.phi (X t u) := by
  have hF := frameHyp_of_band ok.band
  have hI := ok.band.label.interval_open
  have h1 := family_label hF hI fam hq.1.1 u (frameCoeff d X (t, u))
  rw [frameCoeff, family_inverse_apply hF hI fam hq.1.1 u] at h1
  have hmem := chart_mem (fam.chart t hq.1.1) u
  have h2 := flux_speed ok hmem.1 (d.X (X t u))
  have h3 := flux_phi ok ha hq.2
  simp only [uncurry_apply_pair] at h1
  rw [hmem.2, h1] at h2
  rw [frameCoeff] at *
  simp only [uncurry_apply_pair] at *
  rw [← h3, h2, mul_comm]

/-- The `t`-jets of `κ` at `t₀` do not depend on the lifted angles. -/
theorem kappa_jets (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) (jets : d.Jets α) (m : ℕ) (u u' : ℝ × ℝ) :
    jet d.t₀ (fun q => (frameCoeff d X q).1) m u = jet d.t₀ (fun q => (frameCoeff d X q).1) m u' := by
  have hO := dom_open ok fam ha
  have hκ : ContDiffOn ℝ ∞ (fun q => (frameCoeff d X q).1) (dom d X U) :=
    fun q hq => (frameCoeff_smooth ok fam ha hq).fst.contDiffWithinAt
  have hκl : ∀ u, ContDiffAt ℝ ∞ (fun t => (frameCoeff d X (t, u)).1) d.t₀ :=
    fun u => line_contDiffAt hO hκ (dom_line ok fam ha u)
  have hP : ∀ u, ContDiffAt ℝ ∞ (fun t => d.phi (X t u)) d.t₀ ∧
      ∀ i, iteratedDeriv i (fun t => d.phi (X t u)) d.t₀ = 0 := by
    intro u
    have hφ := phi_flat ok ha jets (chart_mem (fam.chart _ ok.mem) u)
    have hc := hφ.2.comp d.t₀ (curve_at ok fam u)
    exact ⟨hc,
      fun i => comp_curve (curve_at ok fam u) i ℝ d.phi hφ.2 hφ.1 i le_rfl⟩
  have hprod : ∀ u v, iteratedDeriv m
      (fun t => d.phi (X t u) * (frameCoeff d X (t, v)).1) d.t₀ = 0 := by
    intro u v
    have := bilinear_line (ContinuousLinearMap.mul ℝ ℝ) (hP u).1 (hκl v) m
      (fun i _ => (hP u).2 i)
    simpa using this
  have hev : ((fun t => (frameCoeff d X (t, u)).1) - fun t => (frameCoeff d X (t, u')).1) =ᶠ[𝓝 d.t₀]
      ((fun t => d.phi (X t u) * (frameCoeff d X (t, u')).1) -
        fun t => d.phi (X t u') * (frameCoeff d X (t, u)).1) := by
    filter_upwards [line_mem hO (dom_line ok fam ha u), line_mem hO (dom_line ok fam ha u')]
      with t h1 h2
    have e1 := kappa_speed ok fam ha h1
    have e2 := kappa_speed ok fam ha h2
    simp only [Pi.sub_apply]
    linear_combination (frameCoeff d X (t, u')).1 * e1 - (frameCoeff d X (t, u)).1 * e2
  have h := hev.iteratedDeriv_eq m
  rw [iteratedDeriv_sub ((hκl u).of_le (by simp)) ((hκl u').of_le (by simp)),
    iteratedDeriv_sub (((hP u).1.mul (hκl u')).of_le (by simp))
      (((hP u').1.mul (hκl u)).of_le (by simp)), hprod, hprod, sub_zero] at h
  exact sub_eq_zero.1 h

theorem kappa_value (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) (jets : d.Jets α) (u : ℝ × ℝ) :
    (frameCoeff d X (d.t₀, u)).1 = (d.a d.t₀)⁻¹ := by
  have e := kappa_speed ok fam ha (dom_line ok fam ha u)
  rw [(phi_flat ok ha jets (chart_mem (fam.chart _ ok.mem) u)).1.value, add_zero] at e
  exact eq_inv_of_mul_eq_one_left e

theorem lambda_smooth (ok : d.Valid) (ha : d.Adapted α U) : ContDiffOn ℝ ∞ (d.Λ α) U := by
  have reg := (adapted_ref ok.toCore ha).regular
  exact (reg.smooth_b.pow 2).mul (contDiffOn_const.add reg.smooth_eta)

/-- `Λ ∘ Y` and `|B|² ∘ Y` have the same `t`-jets at `t₀`. -/
theorem lambda_jets (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) (jets : d.Jets α) (m : ℕ) (u : ℝ × ℝ) :
    jet d.t₀ (pulled d α X 0) m u = iteratedDeriv m (fun t => strengthSq d.B (X t u)) d.t₀ := by
  have hx := chart_mem (fam.chart _ ok.mem) u
  have hB : ContDiffAt ℝ ∞ d.B (X d.t₀ u) :=
    ok.band.equilibrium.field_smooth.contDiffAt (ok.band.label.isOpen.mem_nhds hx.1)
  have hF : ContDiffAt ℝ ∞ (strengthSq d.B) (X d.t₀ u) := hB.norm_sq ℝ
  have hL : ContDiffAt ℝ ∞ (d.Λ α) (X d.t₀ u) :=
    (lambda_smooth ok ha).contDiffAt (ha.isOpen.mem_nhds (ha.inside hx))
  have hz := comp_curve (curve_at ok fam u) m ℝ _ (hF.sub hL) (strength_flat ok ha jets hx) m
    le_rfl
  change iteratedDeriv m ((fun t => strengthSq d.B (X t u)) - fun t => d.Λ α (X t u)) d.t₀ = 0
    at hz
  have h1 : ContDiffAt ℝ ∞ (fun t => strengthSq d.B (X t u)) d.t₀ := by
    have := hF.comp d.t₀ (curve_at ok fam u); exact this
  have h2 : ContDiffAt ℝ ∞ (fun t => d.Λ α (X t u)) d.t₀ := by
    have := hL.comp d.t₀ (curve_at ok fam u); exact this
  rw [iteratedDeriv_sub (h1.of_le (by simp)) (h2.of_le (by simp))] at hz
  exact (sub_eq_zero.1 hz).symm

theorem pulled_step (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) (i : ℕ) :
    EqOn (pulled d α X (i + 1))
      ((fun q => (frameCoeff d X q).1) * dt (pulled d α X i) +
        (fun q => (frameCoeff d X q).2.1) * du (1, 0) (pulled d α X i) +
        (fun q => (frameCoeff d X q).2.2) * du (0, 1) (pulled d α X i)) (dom d X U) := by
  have reg := (adapted_ref ok.toCore ha).regular
  have hF := frameHyp_of_band ok.band
  have hI := ok.band.label.interval_open
  have hiter := smooth_along_iterate ha.isOpen reg.smooth_X (lambda_smooth ok ha)
  rintro ⟨t, u⟩ hq
  have hYd : DifferentiableAt ℝ (uncurry X) (t, u) :=
    (family_at ok fam hq.1).differentiableAt (by simp)
  have hhd : DifferentiableAt ℝ ((along d.X)^[i] (d.Λ α)) (uncurry X (t, u)) :=
    ((hiter i).contDiffAt (ha.isOpen.mem_nhds hq.2)).differentiableAt (by simp)
  have e1 : pulled d α X (i + 1) (t, u) = fderiv ℝ ((along d.X)^[i] (d.Λ α)) (uncurry X (t, u))
      (fderiv ℝ (uncurry X) (t, u) (frameCoeff d X (t, u))) := by
    rw [frameCoeff, family_inverse_apply hF hI fam hq.1.1 u]
    show (along d.X)^[i + 1] (d.Λ α) (uncurry X (t, u)) = _
    rw [iterate_succ_apply']
    rfl
  rw [e1, pull hYd hhd]
  rfl

theorem pulled_smooth (ok : d.Valid) (fam : IsJointFamily d.V d.B d.s d.I X)
    (ha : d.Adapted α U) (i : ℕ) : ContDiffOn ℝ ∞ (pulled d α X i) (dom d X U) := by
  have reg := (adapted_ref ok.toCore ha).regular
  exact (smooth_along_iterate ha.isOpen reg.smooth_X (lambda_smooth ok ha) i).comp
    (fam.smooth.mono inter_subset_left) (fun q hq => hq.2)

end Main

/-! ## Main -/

/-- **Order transfer.** On a valid join with a smooth joint family on the
whole band, if the label derivatives of `|B|²` at fixed lifted angles fail to be constant at
some finite order, then for an adapted reference whose spatial jets match on the joining leaf
the squared reference strength `Λ` has an exact first nonconstant order `j ≥ 1` along the
reference normal `X`.

Let `n₀` be the least failed order (`n₀ ≥ 1` by `leaves.constant`); `Λ = ‖B_*‖²` on `U` and
`B, B_*` agree to all orders on `S` (`Jets`), so `X^i Λ = X^i |B|²` on `S`; `X` agrees to all
orders on `S` with `a(s)⁻¹ Y` for a field `Y` with `Y s = 1` (`Jets`, `radial`), and in the
family variables `Y^i F̃ - ∂_t^i F̃` vanishes to order `n₀ - i + 1` at `t₀` for `i ≤ n₀`; the
triangular change `X^i = a^{-i} Y^i + Σ_{m<i} c_{i,m}(s) Y^m` gives `j = n₀`. -/
theorem exactOrder_of_family {d : IsoJoin} (ok : d.Valid) {X : ℝ → ℝ × ℝ → E3}
    (fam : IsJointFamily d.V d.B d.s d.I X) (ord : ∃ n, ¬ HasFluxStrengthJet d.B X d.t₀ n)
    {α : ℝ → ℝ} {U : Set E3} (ha : d.Adapted α U) (jets : d.Jets α) :
    ∃ j, d.ExactOrder α j := by
  have hO := dom_open ok fam ha
  have hline := dom_line ok fam ha
  obtain ⟨n₀, hn₀, hlt⟩ : ∃ n₀, ¬ HasFluxStrengthJet d.B X d.t₀ n₀ ∧
      ∀ n < n₀, HasFluxStrengthJet d.B X d.t₀ n := by
    classical
    exact ⟨Nat.find ord, Nat.find_spec ord, fun n hn => not_not.1 (Nat.find_min ord hn)⟩
  have hJ := lambda_jets ok fam ha jets
  have hG : ∀ m < n₀, ∀ u u', jet d.t₀ (pulled d α X 0) m u = jet d.t₀ (pulled d α X 0) m u' := by
    intro m hm u u'
    rw [hJ, hJ]
    exact hlt m hm m le_rfl u u'
  have L := leading hO hline (fun q hq => (frameCoeff_smooth ok fam ha hq).fst.contDiffWithinAt)
    (fun q hq => (frameCoeff_smooth ok fam ha hq).snd.fst.contDiffWithinAt)
    (fun q hq => (frameCoeff_smooth ok fam ha hq).snd.snd.contDiffWithinAt)
    (kappa_jets ok fam ha jets) (a₀ := (d.a d.t₀)⁻¹) (kappa_value ok fam ha jets)
    (pulled_smooth ok fam ha) (pulled_step ok fam ha) hG
  have hval : ∀ i u, jet d.t₀ (pulled d α X i) 0 u = (along d.X)^[i] (d.Λ α) (X d.t₀ u) := by
    intro i u
    simp only [jet, iteratedDeriv_zero]
    rfl
  have hS : ∀ x ∈ d.S, ∃ u, X d.t₀ u = x := by
    intro x hx
    have : x ∈ Set.range (X d.t₀) := by rw [(fam.chart _ ok.mem).range_eq]; exact hx
    exact this
  have hmem : ∀ u, X d.t₀ u ∈ d.S := fun u => chart_mem (fam.chart _ ok.mem) u
  refine ⟨n₀, ?_, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos n₀ with h0 | h0
    · exfalso
      apply hn₀
      intro j hj u u'
      obtain rfl : j = 0 := by omega
      simp only [iteratedDeriv_zero, strengthSq]
      rw [ok.leaves.constant _ (hmem u) _ (hmem u')]
    · exact h0
  · intro i hi
    refine ⟨(along d.X)^[i] (d.Λ α) (X d.t₀ 0), fun x hx => ?_⟩
    obtain ⟨u, rfl⟩ := hS x hx
    have h := L i hi.le 0 (Nat.zero_le _) u 0
    rw [hval, hval, zero_add, hG i hi u 0] at h
    linarith
  · rintro ⟨r, hr⟩
    apply hn₀
    intro j hj u u'
    rcases Nat.lt_or_ge j n₀ with hj' | hj'
    · exact hlt j hj' j le_rfl u u'
    · obtain rfl : j = n₀ := le_antisymm hj hj'
      have h := L j le_rfl 0 (Nat.zero_le _) u u'
      rw [hval, hval, zero_add, hr _ (hmem u), hr _ (hmem u'), hJ, hJ] at h
      have ha0 : (d.a d.t₀)⁻¹ ^ j ≠ 0 := pow_ne_zero _ (inv_ne_zero (JoinInputs.speed_ne_zero ok))
      exact mul_left_cancel₀ ha0 (by linarith)

end QS.IsoJoin
