module

public import QS.Proofs.CircularVacuumOneMap
public import QS.Defs.Filling
public import QS.Defs.Equilibrium
public import QS.Defs.FillingExamples
import QS.Lib.Vector3
import QS.Proofs.FillingExampleAngles
import QS.Proofs.FillingExampleCalculus
import QS.Proofs.RotationExampleOrbit
import QS.Proofs.RotationExampleAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Connected.Basic

/-! The band, label and field of the pairing-one collar.

On a thin collar the map `G` is injective modulo the periods, so a choice of preimage defines
the label `lab` (`lab ∘ G = t`) and the field `field` (`field ∘ G = H1 = -H + A`) on
`V = G (slab ε)`. Locally `field = ∇(-pot θ̃ + φ̃)` for the angles of the local inverse, so
`curl = 0`, and `field = q⁻¹ (e_z × x + (e_z × x) × ∇lab)`, so `div = 0`. -/

@[expose] public section

namespace QS.CircularVacuumOne

open Real FillingExample RotationExample Filter Topology
open scoped ContDiff

noncomputable section

/-- A thin collar: positive `|∂_θY|²` and injectivity modulo the period. -/
structure IsCollar (δ ε : ℝ) (Y : ℝ × ℝ → ℝ × ℝ) : Prop where
  pos : 0 < ε
  le : ε ≤ δ
  n2_pos : ∀ m ∈ slab ε, 0 < n2 Y m
  inj : ∀ t ∈ Set.Ioo (-ε) ε, ∀ t' ∈ Set.Ioo (-ε) ε, ∀ θ θ' : ℝ,
    Y (t, θ) = Y (t', θ') → t = t' ∧ SameAngle θ θ'

variable {Y : ℝ × ℝ → ℝ × ℝ} {δ ε : ℝ}

/-! ### Periods -/

theorem Y_sameAngle (h : IsPairingOneSolution δ Y) {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ)
    {θ θ' : ℝ} (hθ : SameAngle θ θ') : Y (t, θ) = Y (t, θ') := by
  obtain ⟨k, hk⟩ := hθ
  have hp : Function.Periodic (fun θ => Y (t, θ)) (2 * π) := h.periodic t ht
  rw [show θ = θ' + (k : ℝ) * (2 * π) by linarith]
  exact (hp.int_mul k) θ'

theorem fderivY_sameAngle (h : IsPairingOneSolution δ Y) {t : ℝ} (ht : t ∈ Set.Ioo (-δ) δ)
    {θ θ' : ℝ} (hθ : SameAngle θ θ') : fderiv ℝ Y (t, θ) = fderiv ℝ Y (t, θ') := by
  have hp : Function.Periodic (fun θ => fderiv ℝ Y (t, θ)) (2 * π) := by
    intro θ
    have e : ((t, θ + 2 * π) : ℝ × ℝ) = (t, θ) + (0, 2 * π) := by ext <;> simp
    simp only
    rw [e, ← fderiv_comp_add_right]
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show ((t, θ) : ℝ × ℝ) ∈ Set.Ioo (-δ) δ ×ˢ Set.univ from ⟨ht, trivial⟩)] with x hx
    have e' : x + ((0 : ℝ), 2 * π) = (x.1, x.2 + 2 * π) := by ext <;> simp
    rw [e']
    exact h.periodic x.1 hx.1 x.2
  obtain ⟨k, hk⟩ := hθ
  rw [show θ = θ' + (k : ℝ) * (2 * π) by linarith]
  exact (hp.int_mul k) θ'

theorem frame_sameAngle {φ φ' : ℝ} (h : SameAngle φ φ') (a b c : ℝ) :
    frame φ a b c = frame φ' a b c := by
  simp [frame, cos_eq_of_sameAngle h, sin_eq_of_sameAngle h]

/-- Two points with the same label and angles equal modulo `2π`. -/
def Congr (m m' : Q) : Prop := m.1 = m'.1 ∧ SameAngle m.2.1 m'.2.1 ∧ SameAngle m.2.2 m'.2.2

theorem congr_mer (h : IsPairingOneSolution δ Y) {m m' : Q} (hm : m ∈ slab δ)
    (c : Congr m m') : Y (m.1, m.2.1) = Y (m'.1, m'.2.1) ∧
      fderiv ℝ Y (m.1, m.2.1) = fderiv ℝ Y (m'.1, m'.2.1) := by
  obtain ⟨e1, e2, -⟩ := c
  have ht := mem_slab.1 hm
  rw [← e1]
  exact ⟨Y_sameAngle h ht e2, fderivY_sameAngle h ht e2⟩

theorem G_congr (h : IsPairingOneSolution δ Y) {m m' : Q} (hm : m ∈ slab δ)
    (c : Congr m m') : G Y m = G Y m' := by
  obtain ⟨e, -⟩ := congr_mer h hm c
  simp only [G]; rw [e]; exact frame_sameAngle c.2.2 _ _ _

theorem ca_congr {m m' : Q} (c : Congr m m') : ca m = ca m' := by
  obtain ⟨k, hk⟩ := c.2.1
  simp only [ca]
  rw [show m.2.1 = m'.2.1 + (k : ℝ) * (2 * π) by linarith, coef_add_int_mul]

theorem H_congr (h : IsPairingOneSolution δ Y) {m m' : Q} (hm : m ∈ slab δ)
    (c : Congr m m') : H Y m = H Y m' := by
  obtain ⟨-, e⟩ := congr_mer h hm c
  have ha := ca_congr c
  simp only [H, n2, P]; rw [e, ha]; exact frame_sameAngle c.2.2 _ _ _

theorem H1_congr (h : IsPairingOneSolution δ Y) {m m' : Q} (hm : m ∈ slab δ)
    (c : Congr m m') : H1 Y m = H1 Y m' := by
  obtain ⟨e', e⟩ := congr_mer h hm c
  have ha := ca_congr c
  simp only [H1, n2, P, rad]; rw [e, e', ha]; exact frame_sameAngle c.2.2 _ _ _

theorem E_congr (h : IsPairingOneSolution δ Y) {m m' : Q} (hm : m ∈ slab δ)
    (c : Congr m m') : E Y m = E Y m' := by
  obtain ⟨e', e⟩ := congr_mer h hm c
  have ha := ca_congr c
  simp only [E, n2, P, rad]; rw [e, e', ha]; exact frame_sameAngle c.2.2 _ _ _

/-- `G` is injective modulo the periods on the collar. -/
theorem G_inj (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m m' : Q}
    (hm : m ∈ slab ε) (hm' : m' ∈ slab ε) (e : G Y m = G Y m') : Congr m m' := by
  have hr := rad_pos h (slab_mono C.le hm)
  have hr' := rad_pos h (slab_mono C.le hm')
  have eq := congrArg FillingExample.q e
  simp only [G, q_frame] at eq
  have hρ : (Y (m.1, m.2.1)).1 = (Y (m'.1, m'.2.1)).1 := by
    simp only [rad] at hr hr'; nlinarith
  have e0 := congrArg (fun x : E3 => x 0) e
  have e1 := congrArg (fun x : E3 => x 1) e
  have e2 := congrArg (fun x : E3 => x 2) e
  simp only [G, frame_apply0, frame_apply1, frame_apply2] at e0 e1 e2
  rw [hρ] at e0 e1
  have hr'' : (Y (m'.1, m'.2.1)).1 ≠ 0 := hr'.ne'
  have hc : cos m.2.2 = cos m'.2.2 := by
    have := mul_left_cancel₀ hr'' (by linarith : (Y (m'.1, m'.2.1)).1 * cos m.2.2 =
      (Y (m'.1, m'.2.1)).1 * cos m'.2.2)
    exact this
  have hs : sin m.2.2 = sin m'.2.2 := by
    have := mul_left_cancel₀ hr'' (by linarith : (Y (m'.1, m'.2.1)).1 * sin m.2.2 =
      (Y (m'.1, m'.2.1)).1 * sin m'.2.2)
    exact this
  have hY : Y (m.1, m.2.1) = Y (m'.1, m'.2.1) := Prod.ext hρ (by linarith)
  obtain ⟨t1, t2⟩ := C.inj _ (mem_slab.1 hm) _ (mem_slab.1 hm') _ _ hY
  exact ⟨t1, t2, sameAngle_of_cos_sin hc hs⟩

/-! ### Band, label and field -/

variable (Y ε)

/-- The collar. -/
def V : Set E3 := G Y '' slab ε

/-- A chosen preimage. -/
def preim (x : E3) : Q := Classical.epsilon fun m => m ∈ slab ε ∧ G Y m = x

/-- The label. -/
def lab (x : E3) : ℝ := (preim Y ε x).1

/-- The pairing-one field. -/
def field (x : E3) : E3 := H1 Y (preim Y ε x)

variable {Y ε}

theorem preim_spec {x : E3} (hx : x ∈ V Y ε) : preim Y ε x ∈ slab ε ∧ G Y (preim Y ε x) = x := by
  obtain ⟨m, hm, e⟩ := hx
  exact Classical.epsilon_spec (p := fun m => m ∈ slab ε ∧ G Y m = x) ⟨m, hm, e⟩

theorem preim_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : Congr (preim Y ε (G Y m)) m :=
  G_inj h C (preim_spec ⟨m, hm, rfl⟩).1 hm (preim_spec ⟨m, hm, rfl⟩).2

theorem lab_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : lab Y ε (G Y m) = m.1 :=
  (preim_G h C hm).1

theorem field_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : field Y ε (G Y m) = H1 Y m :=
  H1_congr h (slab_mono C.le (preim_spec ⟨m, hm, rfl⟩).1) (preim_G h C hm)

/-! ### The local inverse -/

/-- The differential as a linear equivalence. -/
def dGequiv (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : Q ≃L[ℝ] E3 :=
  (LinearEquiv.ofBijective (fderiv ℝ (G Y) m : Q →ₗ[ℝ] E3)
    ⟨dG_injective h (slab_mono C.le hm) (C.n2_pos m hm),
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1
        (dG_injective h (slab_mono C.le hm) (C.n2_pos m hm))⟩).toContinuousLinearEquiv

theorem hasFDerivAt_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) :
    HasFDerivAt (G Y) ((dGequiv h C hm : Q ≃L[ℝ] E3) : Q →L[ℝ] E3) m := by
  have e : ((dGequiv h C hm : Q ≃L[ℝ] E3) : Q →L[ℝ] E3) = fderiv ℝ (G Y) m := by
    ext w <;> rfl
  rw [e]
  exact ((contDiffAt_G h (slab_mono C.le hm)).differentiableAt (by simp)).hasFDerivAt

theorem dG_surjective (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) (v : E3) : ∃ w, dG Y m w = v := by
  obtain ⟨w, hw⟩ := (dGequiv h C hm).surjective v
  refine ⟨w, ?_⟩
  rw [← fderiv_G_eq h (slab_mono C.le hm)]
  exact hw

/-- A local smooth inverse on an open neighbourhood. -/
theorem exists_local_inverse (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {x : E3}
    (hx : x ∈ V Y ε) : ∃ N : Set E3, IsOpen N ∧ x ∈ N ∧ ∃ σ : E3 → Q,
      ∀ y ∈ N, σ y ∈ slab ε ∧ G Y (σ y) = y ∧ ContDiffAt ℝ ∞ σ y := by
  obtain ⟨m, hm, rfl⟩ := hx
  have hG := contDiffAt_G h (slab_mono C.le hm)
  set Φ := hG.toOpenPartialHomeomorph (G Y) (hasFDerivAt_G h C hm) (by simp)
  have hsrc : m ∈ Φ.source := hG.mem_toOpenPartialHomeomorph_source _ _
  have htgt : G Y m ∈ Φ.target :=
    hG.image_mem_toOpenPartialHomeomorph_target (hasFDerivAt_G h C hm) (by simp)
  refine ⟨Φ.target ∩ Φ.symm ⁻¹' slab ε,
    Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target (isOpen_slab ε), ⟨htgt, ?_⟩,
    Φ.symm, fun y hy => ⟨hy.2, Φ.right_inv hy.1, ?_⟩⟩
  · show Φ.symm (G Y m) ∈ slab ε
    have : Φ.symm (G Y m) = m := Φ.left_inv hsrc
    rw [this]; exact hm
  · exact Φ.contDiffAt_symm hy.1 (hasFDerivAt_G h C hy.2)
      (contDiffAt_G h (slab_mono C.le hy.2))

theorem fderiv_inverse (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {N : Set E3}
    (hN : IsOpen N) {σ : E3 → Q}
    (hσ : ∀ y ∈ N, σ y ∈ slab ε ∧ G Y (σ y) = y ∧ ContDiffAt ℝ ∞ σ y) {y : E3} (hy : y ∈ N)
    (w : Q) : fderiv ℝ σ y (dG Y (σ y) w) = w := by
  obtain ⟨h1, h2, h3⟩ := hσ y hy
  have hGd : HasFDerivAt (G Y) (fderiv ℝ (G Y) (σ y)) (σ y) :=
    ((contDiffAt_G h (slab_mono C.le h1)).differentiableAt (by simp)).hasFDerivAt
  have hσd : HasFDerivAt σ (fderiv ℝ σ y) y := (h3.differentiableAt (by simp)).hasFDerivAt
  have hc := hGd.comp y hσd
  have hev : G Y ∘ σ =ᶠ[𝓝 y] id := by
    filter_upwards [hN.mem_nhds hy] with z hz
    exact (hσ z hz).2.1
  have hid := (hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hev
  have e := hc.unique hid
  have inj := dG_injective h (slab_mono C.le h1) (C.n2_pos _ h1)
  apply inj
  have := congrArg (fun L : E3 →L[ℝ] E3 => L (dG Y (σ y) w)) e
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_id',
    id_eq] at this
  rw [this, fderiv_G_eq h (slab_mono C.le h1)]

/-- A gradient is determined by its values on the image of `dG`. -/
theorem gradient_eq_of_dual (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {f : E3 → ℝ}
    {y : E3} {m : Q} (hm : m ∈ slab ε) {c : E3}
    (hf : ∀ w, fderiv ℝ f y (dG Y m w) = inner ℝ c (dG Y m w)) : gradient f y = c := by
  apply ext_inner_right ℝ
  intro v
  obtain ⟨w, rfl⟩ := dG_surjective h C hm v
  rw [← fderiv_eq_inner_gradient, hf]

theorem field_eq_H (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) {y : E3} (hy : G Y m = y) : field Y ε y = H1 Y m := by
  rw [← hy, field_G h C hm]

theorem lab_eq (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) {y : E3} (hy : G Y m = y) : lab Y ε y = m.1 := by
  rw [← hy, lab_G h C hm]

/-- In a local inverse chart: the label is the first coordinate, its gradient is `E`. -/
theorem local_label (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {N : Set E3}
    (hN : IsOpen N) {σ : E3 → Q}
    (hσ : ∀ y ∈ N, σ y ∈ slab ε ∧ G Y (σ y) = y ∧ ContDiffAt ℝ ∞ σ y) {y : E3} (hy : y ∈ N) :
    lab Y ε =ᶠ[𝓝 y] (fun z => (σ z).1) ∧ ContDiffAt ℝ ∞ (lab Y ε) y ∧
      gradient (lab Y ε) y = E Y (σ y) ∧ ∀ w, fderiv ℝ (lab Y ε) y (dG Y (σ y) w) = w.1 := by
  have hev : lab Y ε =ᶠ[𝓝 y] (fun z => (σ z).1) := by
    filter_upwards [hN.mem_nhds hy] with z hz
    exact lab_eq h C (hσ z hz).1 (hσ z hz).2.1
  obtain ⟨h1, -, h3⟩ := hσ y hy
  have hc : ContDiffAt ℝ ∞ (fun z => (σ z).1) y := contDiffAt_fst.comp y h3
  have hσd : HasFDerivAt σ (fderiv ℝ σ y) y := (h3.differentiableAt (by simp)).hasFDerivAt
  have hfst : HasFDerivAt (fun z => (σ z).1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (fderiv ℝ σ y)) y :=
    hasFDerivAt_fst.comp y hσd
  have hd : ∀ w, fderiv ℝ (lab Y ε) y (dG Y (σ y) w) = w.1 := by
    intro w
    rw [hev.fderiv_eq, hfst.fderiv]
    simp [fderiv_inverse h C hN hσ hy w]
  refine ⟨hev, hc.congr_of_eventuallyEq hev, ?_, hd⟩
  apply gradient_eq_of_dual h C h1
  intro w
  rw [hd, inner_E_dG h (slab_mono C.le h1) (C.n2_pos _ h1)]

/-- The potential `-pot θ̃ + φ̃` of the local inverse has gradient `H1`. -/
theorem local_angle (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {N : Set E3}
    (hN : IsOpen N) {σ : E3 → Q}
    (hσ : ∀ y ∈ N, σ y ∈ slab ε ∧ G Y (σ y) = y ∧ ContDiffAt ℝ ∞ σ y) {y : E3} (hy : y ∈ N) :
    ContDiffAt ℝ ∞ (fun z => -pot (σ z).2.1 + (σ z).2.2) y ∧
      gradient (fun z => -pot (σ z).2.1 + (σ z).2.2) y = H1 Y (σ y) := by
  obtain ⟨h1, -, h3⟩ := hσ y hy
  let pr : Q →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let pr2 : Q →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hπ : (fun z => (σ z).2.1) = pr ∘ σ := rfl
  have hπ2 : (fun z => (σ z).2.2) = pr2 ∘ σ := rfl
  have hσd : HasFDerivAt σ (fderiv ℝ σ y) y := (h3.differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun z => (σ z).2.1) (pr.comp (fderiv ℝ σ y)) y := by
    rw [hπ]; exact pr.hasFDerivAt.comp y hσd
  have hd2 : HasFDerivAt (fun z => (σ z).2.2) (pr2.comp (fderiv ℝ σ y)) y := by
    rw [hπ2]; exact pr2.hasFDerivAt.comp y hσd
  have hp : HasFDerivAt (fun z => pot (σ z).2.1)
      ((pairingOneCoef (σ y).2.1)⁻¹ • pr.comp (fderiv ℝ σ y)) y :=
    (hasDerivAt_pot _).comp_hasFDerivAt y hd
  have hsum : HasFDerivAt (fun z => -pot (σ z).2.1 + (σ z).2.2)
      (-((pairingOneCoef (σ y).2.1)⁻¹ • pr.comp (fderiv ℝ σ y)) + pr2.comp (fderiv ℝ σ y)) y :=
    hp.neg.add hd2
  have hc1 : ContDiffAt ℝ ∞ (fun z => (σ z).2.1) y := by
    rw [hπ]; exact pr.contDiff.contDiffAt.comp y h3
  have hc2 : ContDiffAt ℝ ∞ (fun z => (σ z).2.2) y := by
    rw [hπ2]; exact pr2.contDiff.contDiffAt.comp y h3
  refine ⟨((contDiff_pot.contDiffAt.comp y hc1).neg).add hc2, ?_⟩
  apply gradient_eq_of_dual h C h1
  intro w
  rw [hsum.fderiv, H1_eq, inner_add_left, inner_neg_left,
    inner_H_dG h (slab_mono C.le h1) (C.n2_pos _ h1), inner_A_dG h (slab_mono C.le h1)]
  simp [pr, pr2, fderiv_inverse h C hN hσ hy w, ca]
  ring

theorem curl_congr {X Z : E3 → E3} {x : E3} (h : X =ᶠ[𝓝 x] Z) : curl X x = curl Z x := by
  simp [curl, partialDeriv, h.fderiv_eq]

theorem V_open (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) : IsOpen (V Y ε) := by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨N, hN, hxN, σ, hσ⟩ := exists_local_inverse h C hx
  exact ⟨N, fun z hz => ⟨σ z, (hσ z hz).1, (hσ z hz).2.1⟩, hN, hxN⟩

theorem lab_contDiffAt (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {y : E3}
    (hy : y ∈ V Y ε) : ContDiffAt ℝ ∞ (lab Y ε) y := by
  obtain ⟨N, hN, hyN, σ, hσ⟩ := exists_local_inverse h C hy
  exact (local_label h C hN hσ hyN).2.1

theorem lab_smooth (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) :
    ContDiffOn ℝ ∞ (lab Y ε) (V Y ε) := fun y hy => (lab_contDiffAt h C hy).contDiffWithinAt

/-- The field is locally a gradient. -/
theorem field_local_gradient (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {y : E3}
    (hy : y ∈ V Y ε) : ∃ θ : E3 → ℝ, ContDiffAt ℝ ∞ θ y ∧ field Y ε =ᶠ[𝓝 y] gradient θ := by
  obtain ⟨N, hN, hyN, σ, hσ⟩ := exists_local_inverse h C hy
  refine ⟨fun z => -pot (σ z).2.1 + (σ z).2.2, (local_angle h C hN hσ hyN).1, ?_⟩
  filter_upwards [hN.mem_nhds hyN] with z hz
  rw [(local_angle h C hN hσ hz).2]
  exact field_eq_H h C (hσ z hz).1 (hσ z hz).2.1

theorem curl_field (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {y : E3}
    (hy : y ∈ V Y ε) : curl (field Y ε) y = 0 := by
  obtain ⟨θ, hθ, hev⟩ := field_local_gradient h C hy
  rw [curl_congr hev]
  exact curl_gradient_eq_zero (hθ.of_le (WithTop.coe_le_coe.2 le_top))

theorem field_smooth (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) :
    ContDiffOn ℝ ∞ (field Y ε) (V Y ε) := by
  intro y hy
  obtain ⟨θ, hθ, hev⟩ := field_local_gradient h C hy
  apply ContDiffAt.contDiffWithinAt
  apply ContDiffAt.congr_of_eventuallyEq _ hev
  let D : (E3 →L[ℝ] ℝ) →L[ℝ] E3 :=
    (InnerProductSpace.toDual ℝ E3).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hg : gradient θ = fun z => D (fderiv ℝ θ z) := rfl
  rw [hg]
  exact D.contDiff.contDiffAt.comp y (hθ.fderiv_right (by simp))

/-- The field from the label: `field = q⁻¹ (∇lab × e_z × x)`, at a chart point. -/
theorem H_formula (h : IsPairingOneSolution δ Y) {m : Q} (hm : m ∈ slab δ)
    (hn : 0 < n2 Y m) :
    H Y m = (FillingExample.q (G Y m))⁻¹ • cross (E Y m) (cross north (G Y m)) := by
  have hr := (rad_pos h hm).ne'
  have ha := (ca_pos m).ne'
  simp only [G, H, E, cross_north_frame, cross_frame, q_frame, frame_smul]
  simp only [rad] at hr
  have hn' := hn.ne'
  simp only [n2, rad] at hn' ⊢
  congr 1 <;> field_simp <;> ring

/-- The pairing-one field from the label: `H1 = q⁻¹ (e_z × x + (e_z × x) × ∇lab)`. -/
theorem H1_formula (h : IsPairingOneSolution δ Y) {m : Q} (hm : m ∈ slab δ)
    (hn : 0 < n2 Y m) :
    H1 Y m = (FillingExample.q (G Y m))⁻¹ •
      (cross north (G Y m) + cross (cross north (G Y m)) (E Y m)) := by
  have hr := (rad_pos h hm).ne'
  have ha := (ca_pos m).ne'
  simp only [G, H1, E, cross_north_frame, cross_frame, q_frame, frame_smul, frame_add]
  simp only [rad] at hr
  have hn' := hn.ne'
  simp only [n2, rad] at hn' ⊢
  congr 1 <;> field_simp <;> ring

theorem curl_cross_north_apply (x : E3) :
    curl (cross north) x = !₂[0, 0, 2] := by
  apply ext3 <;>
    simp [curl, partialDeriv, fderiv_cross_north, cross_north_apply] <;> norm_num

theorem divergence_field (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {y : E3}
    (hy : y ∈ V Y ε) : divergence (field Y ε) y = 0 := by
  have hV := V_open h C
  obtain ⟨N, hN, hyN, σ, hσ⟩ := exists_local_inverse h C hy
  have hev : field Y ε =ᶠ[𝓝 y]
      fun z => (FillingExample.q z)⁻¹ •
        (cross north z + cross (cross north z) (gradient (lab Y ε) z)) := by
    filter_upwards [hN.mem_nhds hyN] with z hz
    obtain ⟨h1, h2, -⟩ := hσ z hz
    rw [field_eq_H h C h1 h2, (local_label h C hN hσ hz).2.2.1,
      H1_formula h (slab_mono C.le h1) (C.n2_pos _ h1), h2]
  rw [divergence_congr hev]
  have hgr : ContDiffOn ℝ ∞ (gradient (lab Y ε)) (V Y ε) := contDiffOn_gradient (lab_smooth h C) hV
  have hgd : DifferentiableAt ℝ (gradient (lab Y ε)) y :=
    (hgr.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ (cross north) y := contDiff_cross_north.differentiable (by simp) y
  have hWd : DifferentiableAt ℝ (fun z => cross (cross north z) (gradient (lab Y ε) z)) y :=
    ((contDiffOn_cross contDiff_cross_north.contDiffOn hgr).contDiffAt
      (hV.mem_nhds hy)).differentiableAt (by simp)
  have hXd : DifferentiableAt ℝ
      (fun z => cross north z + cross (cross north z) (gradient (lab Y ε) z)) y :=
    hZd.add hWd
  obtain ⟨m, hm, rfl⟩ := hy
  have hq0 : FillingExample.q (G Y m) ≠ 0 := by
    simp only [G, q_frame]; have := rad_pos h (slab_mono C.le hm); simp only [rad] at this
    positivity
  have hqd : HasFDerivAt FillingExample.q
      (lin3 (2 * (G Y m) 0) (2 * (G Y m) 1) 0) (G Y m) :=
    d3_congr (d3_add (d3_sq (hasFDerivAt_coord0 (G Y m))) (d3_sq (hasFDerivAt_coord1 (G Y m))))
      (by ring) (by ring) (by ring)
  have hinv := d3_inv hqd hq0
  rw [divergence_smul hinv.differentiableAt hXd, divergence_add hZd hWd, divergence_cross_north,
    divergence_cross hZd hgd,
    curl_gradient_eq_zero ((lab_contDiffAt h C ⟨m, hm, rfl⟩).of_le (WithTop.coe_le_coe.2 le_top)),
    curl_cross_north_apply, hinv.fderiv, lin3_apply]
  simp only [inner_zero_right, zero_sub, inner_eq3, PiLp.add_apply, WithLp.ofLp_add,
    Pi.add_apply, cross_apply0, cross_apply1, cross_apply2,
    cross_north_apply, fin3_apply0, fin3_apply1, fin3_apply2]
  unfold FillingExample.q at hq0 ⊢
  field_simp
  ring

theorem field_ne_zero (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {y : E3}
    (hy : y ∈ V Y ε) : field Y ε y ≠ 0 := by
  obtain ⟨m, hm, rfl⟩ := hy
  rw [field_G h C hm, H1]
  apply frame_ne_zero
  have hr := rad_pos h (slab_mono C.le hm)
  have : 0 < (rad Y m)⁻¹ ^ 2 := by positivity
  have h0 : 0 ≤ (-((P Y m).1 / (ca m * n2 Y m))) ^ 2 := sq_nonneg _
  have h1 : 0 ≤ (-((P Y m).2 / (ca m * n2 Y m))) ^ 2 := sq_nonneg _
  linarith

theorem equilibrium (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) :
    IsEquilibrium (V Y ε) (field Y ε) (fun _ => 0) where
  isOpen := V_open h C
  field_smooth := field_smooth h C
  pressure_smooth := contDiffOn_const
  nonzero _ hy := field_ne_zero h C hy
  solenoidal _ hy := divergence_field h C hy
  balance y hy := by
    rw [curl_field h C hy, gradient_fun_const]
    simp [cross]

/-! ### The label -/

theorem gradient_lab_G (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {m : Q}
    (hm : m ∈ slab ε) : gradient (lab Y ε) (G Y m) = E Y m ∧
      ∀ w, fderiv ℝ (lab Y ε) (G Y m) (dG Y m w) = w.1 := by
  obtain ⟨N, hN, hyN, σ, hσ⟩ := exists_local_inverse h C ⟨m, hm, rfl⟩
  obtain ⟨h1, h2, -⟩ := hσ _ hyN
  obtain ⟨-, -, hg, -⟩ := local_label h C hN hσ hyN
  have c := G_inj h C h1 hm h2
  have hE : E Y (σ (G Y m)) = E Y m := E_congr h (slab_mono C.le h1) c
  refine ⟨hg.trans hE, fun w => ?_⟩
  rw [fderiv_eq_inner_gradient, hg, hE, inner_E_dG h (slab_mono C.le hm) (C.n2_pos _ hm)]

theorem leaf_eq (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) : leaf (V Y ε) (lab Y ε) t = Set.range fun u => G Y (t, u) := by
  ext x
  constructor
  · rintro ⟨hx, hl⟩
    obtain ⟨hm, e⟩ := preim_spec hx
    refine ⟨(preim Y ε x).2, ?_⟩
    rw [← hl]
    exact e
  · rintro ⟨u, rfl⟩
    have hm : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
    exact ⟨⟨_, hm, rfl⟩, lab_G h C hm⟩

theorem sameAngle_toIcoMod (b : ℝ) : SameAngle (toIcoMod two_pi_pos 0 b) b :=
  ⟨-toIcoDiv two_pi_pos 0 b, by rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩

theorem continuous_slice (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) : ContDiff ℝ ∞ fun u : ℝ × ℝ => G Y (t, u) := by
  rw [contDiff_iff_contDiffAt]
  intro u
  have hm : ((t, u) : Q) ∈ slab ε := mem_slab.2 ht
  exact (contDiffAt_G h (slab_mono C.le hm)).comp u
    ((contDiff_const.prodMk contDiff_id).contDiffAt)

theorem range_slice (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) {t : ℝ}
    (ht : t ∈ Set.Ioo (-ε) ε) : (Set.range fun u => G Y (t, u)) =
      (fun u => G Y (t, u)) '' (Set.Icc 0 (2 * π) ×ˢ Set.Icc 0 (2 * π)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨u, rfl⟩
    have h1 := toIcoMod_mem_Ico two_pi_pos 0 u.1
    have h2 := toIcoMod_mem_Ico two_pi_pos 0 u.2
    refine ⟨(toIcoMod two_pi_pos 0 u.1, toIcoMod two_pi_pos 0 u.2),
      ⟨⟨h1.1, by linarith [h1.2]⟩, ⟨h2.1, by linarith [h2.2]⟩⟩, ?_⟩
    apply G_congr h (mem_slab.2 ⟨by linarith [ht.1, C.le], by linarith [ht.2, C.le]⟩)
    exact ⟨rfl, sameAngle_toIcoMod _, sameAngle_toIcoMod _⟩
  · rintro _ ⟨u, -, rfl⟩
    exact ⟨u, rfl⟩

theorem regularLabel (h : IsPairingOneSolution δ Y) (C : IsCollar δ ε Y) :
    IsRegularLabel (V Y ε) (field Y ε) (fun _ => 0) (lab Y ε) (Set.Ioo (-ε) ε) where
  isOpen := V_open h C
  interval_open := isOpen_Ioo
  interval_connected := Set.ordConnected_Ioo
  interval_nonempty := ⟨0, neg_lt_zero.2 C.pos, C.pos⟩
  image_eq := by
    ext t
    constructor
    · rintro ⟨_, ⟨m, hm, rfl⟩, rfl⟩
      rw [lab_G h C hm]; exact mem_slab.1 hm
    · intro ht
      have hm : ((t, (0, 0)) : Q) ∈ slab ε := mem_slab.2 ht
      exact ⟨_, ⟨_, hm, rfl⟩, lab_G h C hm⟩
  smooth := lab_smooth h C
  regular := by
    rintro _ ⟨m, hm, rfl⟩
    rw [(gradient_lab_G h C hm).1, E]
    apply frame_ne_zero
    have hn := C.n2_pos m hm
    have hr := rad_pos h (slab_mono C.le hm)
    have ha := ca_pos m
    simp only [n2] at hn ⊢
    have : (rad Y m * (P Y m).2 / (ca m * ((P Y m).1 ^ 2 + (P Y m).2 ^ 2))) ^ 2 + 0 ^ 2 +
        (-(rad Y m * (P Y m).1) / (ca m * ((P Y m).1 ^ 2 + (P Y m).2 ^ 2))) ^ 2 =
        rad Y m ^ 2 / (ca m ^ 2 * ((P Y m).1 ^ 2 + (P Y m).2 ^ 2)) := by
      field_simp; ring
    rw [this]
    positivity
  tangent := by
    rintro _ ⟨m, hm, rfl⟩
    rw [(gradient_lab_G h C hm).1, field_G h C hm, H1, E, inner_frame]
    ring
  compact t ht := by
    rw [leaf_eq h C ht, range_slice h C ht]
    exact (isCompact_Icc.prod isCompact_Icc).image (continuous_slice h C ht).continuous
  connected t ht := by
    rw [leaf_eq h C ht]
    exact isConnected_range (continuous_slice h C ht).continuous
  pressure _ _ _ _ _ _ := rfl

end

end QS.CircularVacuumOne
