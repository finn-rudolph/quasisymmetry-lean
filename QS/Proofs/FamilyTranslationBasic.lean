module

public import QS.Defs.FamilyTranslation
public import QS.Proofs.RegularActionLeaf
import QS.Proofs.RegularActionAlgebra
import QS.Proofs.AngularDefectFlow
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Facts about an arbitrary translation `IsFamilyTranslation V B s I X M N Φ Z` of a joint family
on a regular band.

Every point of `V` is `X t u` for some `t ∈ I`, so the orbit clause determines `Φ` and `Z` on
`V`:
`Z = W(A(s), a(s))` with the frame field `W` of `JointBoozerAtlas` and the profiles
`A = b(N, M)`, `a = c(N, M)` (the two Boozer rows on the fixed vector `k = (N, M)`,
`pairProf`, `speedProf`). The proofs of `fderiv_chart`, `field_inv` and `det_eq` follow
`RegularActionCalc`. Its `Setting` requires a primitive phase, so the arguments here are
stated without that extra assumption.

* `fderiv_chart`: `DΦ_v(X_t u) DX_t(u) w = DX_t(u + v k) w`;
* `field_inv`: `DΦ_v Y = Y ∘ Φ_v` for `Y = B/F`, since `Y = W(1, 0) = DX_t(u) y` for a constant
  `y`;
* `det_eq`: `det DΦ_v = F / F ∘ Φ_v`, by the triple product of `∇s` and the two chart partials,
  `DX(1,0) × DX(0,1) = Δ/F ∇s` with the constant row determinant `Δ`. -/

@[expose] public section

namespace QS.Translation

open scoped ContDiff Topology
open Filter JointBoozer RegularAction

/-- The pairing profile `A(t) = b_t(N, M)`. -/
noncomputable def pairProf (B : E3 → E3) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (t : ℝ) : ℝ :=
  bval B (X t) ((N : ℝ), (M : ℝ))

/-- The speed profile `a(t) = c_t(N, M)`. -/
noncomputable def speedProf (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ)
    (t : ℝ) : ℝ :=
  cval B s (X t) ((N : ℝ), (M : ℝ))

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}

theorem mem_I (hb : IsRegularBand V B p s I) {x : E3} (hx : x ∈ V) : s x ∈ I :=
  hb.label.image_eq ▸ Set.mem_image_of_mem s hx

/-- Every point of the band lies on a chart of the family. -/
theorem exists_chart (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X) {x : E3}
    (hx : x ∈ V) : ∃ t ∈ I, ∃ u : ℝ × ℝ, X t u = x := by
  have ht := mem_I hb hx
  have : x ∈ Set.range (X (s x)) := by rw [(hX.chart _ ht).range_eq]; exact ⟨hx, rfl⟩
  obtain ⟨u, hu⟩ := this
  exact ⟨s x, ht, u, hu⟩

theorem contDiffOn_pairProf (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X) :
    ContDiffOn ℝ ∞ (pairProf B X M N) I := fun _ ht =>
  (((contDiffAt_rowB (frameHyp_of_band hb) hb.label.interval_open hX ht (1, 0)).mul
    contDiffAt_const).add ((contDiffAt_rowB (frameHyp_of_band hb) hb.label.interval_open hX ht
      (0, 1)).mul contDiffAt_const)).contDiffWithinAt

theorem contDiffOn_speedProf (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X) :
    ContDiffOn ℝ ∞ (speedProf B s X M N) I := fun _ ht =>
  (((contDiffAt_rowC (frameHyp_of_band hb) hb.label.interval_open hX ht (1, 0)).mul
    contDiffAt_const).add ((contDiffAt_rowC (frameHyp_of_band hb) hb.label.interval_open hX ht
      (0, 1)).mul contDiffAt_const)).contDiffWithinAt

/-- The profiles have no common zero: `DX_t(0)(N, M) ≠ 0`. -/
theorem prof_ne (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X)
    (hc : Nat.Coprime M.natAbs N.natAbs) {t : ℝ} (ht : t ∈ I) :
    pairProf B X M N t ≠ 0 ∨ speedProf B s X M N t ≠ 0 := by
  by_contra hcon
  simp only [not_or, not_not] at hcon
  apply pair_ne_zero hc
  apply (hX.chart t ht).immersion 0
  rw [map_zero, chart_fderiv_val (frameHyp_of_band hb) (hX.chart t ht)]
  simp only [pairProf, speedProf] at hcon
  rw [hcon.1, hcon.2, frameField_zero]

section Translation

variable (hb : IsRegularBand V B p s I) (h : IsFamilyTranslation V B s I X M N Φ Z)
include hb h

omit hb in
/-- The orbit clause with `ε = 1`. -/
theorem orbit_vec {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) :
    Z (X t u) = fderiv ℝ (X t) u ((N : ℝ), (M : ℝ)) ∧
      ∀ v : ℝ, Φ v (X t u) = X t (u + v • ((N : ℝ), (M : ℝ))) := by
  have := h.orbit t ht u
  simpa only [one_smul] using this

/-- **The generator is the frame field of the profiles.** -/
theorem gen_eq {x : E3} (hx : x ∈ V) :
    Z x = frameField B s (pairProf B X M N (s x)) (speedProf B s X M N (s x)) x := by
  obtain ⟨t, ht, u, rfl⟩ := exists_chart hb h.family hx
  rw [(orbit_vec h ht u).1, chart_fderiv_val (frameHyp_of_band hb) (h.family.chart t ht),
    (chart_mem (h.family.chart t ht) u).2]
  rfl

theorem act_mem {x : E3} (hx : x ∈ V) (v : ℝ) : Φ v x ∈ V ∧ s (Φ v x) = s x := by
  obtain ⟨t, ht, u, rfl⟩ := exists_chart hb h.family hx
  rw [(orbit_vec h ht u).2 v, (chart_mem (h.family.chart t ht) u).2]
  exact chart_mem (h.family.chart t ht) _

theorem tangent {x : E3} (hx : x ∈ V) : fderiv ℝ s x (Z x) = 0 := by
  rw [fderiv_eq_inner_gradient, gen_eq hb h hx]
  exact inner_gradient_frameField (hb.label.tangent x hx) _ _

theorem pairing_eq {x : E3} (hx : x ∈ V) : angularPairing B Z x = pairProf B X M N (s x) := by
  unfold angularPairing
  rw [gen_eq hb h hx]
  exact inner_frameField (hb.equilibrium.nonzero x hx) _ _

theorem cross_eq {x : E3} (hx : x ∈ V) :
    cross (B x) (Z x) = speedProf B s X M N (s x) • gradient s x := by
  rw [gen_eq hb h hx]
  exact cross_frameField (hb.equilibrium.nonzero x hx) (hb.label.tangent x hx) _ _

/-- `DΦ_v(X_t u) DX_t(u) w = DX_t(u + v k) w`. -/
theorem fderiv_chart {t : ℝ} (ht : t ∈ I) (u w : ℝ × ℝ) (v : ℝ) :
    fderiv ℝ (Φ v) (X t u) (fderiv ℝ (X t) u w) =
      fderiv ℝ (X t) (u + v • ((N : ℝ), (M : ℝ))) w := by
  have hd := h.action.differentiableAt_slice hb.label.isOpen
    (chart_mem (h.family.chart t ht) u).1 v
  have hXd := chart_differentiable (h.family.chart t ht)
  have hcomp : Φ v ∘ X t = fun u' => X t (u' + v • ((N : ℝ), (M : ℝ))) :=
    funext fun u' => (orbit_vec h ht u').2 v
  have e := fderiv_comp u hd (hXd u)
  rw [hcomp, fderiv_comp_add_right] at e
  have := congrArg (fun L => L w) e
  simpa using this.symm

/-- **`DΦ_v Y = Y ∘ Φ_v`** for `Y = B/F`. -/
theorem field_inv {x : E3} (hx : x ∈ V) (v : ℝ) :
    fderiv ℝ (Φ v) x ((strengthSq B x)⁻¹ • B x) =
      (strengthSq B (Φ v x))⁻¹ • B (Φ v x) := by
  have hF := frameHyp_of_band hb
  obtain ⟨t, ht, u, rfl⟩ := exists_chart hb h.family hx
  obtain ⟨w, hw1, hw2⟩ := exists_val hF (h.family.chart t ht) 1 0
  have hY : ∀ u', (strengthSq B (X t u'))⁻¹ • B (X t u') = fderiv ℝ (X t) u' w := by
    intro u'
    rw [chart_fderiv_val hF (h.family.chart t ht), hw1, hw2]
    simp [frameField, strengthSq]
  rw [hY, fderiv_chart hb h ht, ← hY, (orbit_vec h ht u).2 v]

/-- **`det DΦ_v = F / F ∘ Φ_v`.** -/
theorem det_eq {x : E3} (hx : x ∈ V) (v : ℝ) :
    LinearMap.det (fderiv ℝ (Φ v) x).toLinearMap = strengthSq B x / strengthSq B (Φ v x) := by
  have hF := frameHyp_of_band hb
  have hV := hb.label.isOpen
  obtain ⟨t, ht, u, rfl⟩ := exists_chart hb h.family hx
  have hX := h.family.chart t ht
  set L := fderiv ℝ (Φ v) (X t u) with hL
  set y := Φ v (X t u) with hy
  have hyV : y ∈ V := (act_mem hb h hx v).1
  have hy' : X t (u + v • ((N : ℝ), (M : ℝ))) = y := ((orbit_vec h ht u).2 v).symm
  have hlab : ∀ n : E3, inner ℝ (gradient s y) (L n) = inner ℝ (gradient s (X t u)) n := by
    intro n
    have hsd : DifferentiableAt ℝ s y := (hF.contDiffAt_label hyV).differentiableAt (by simp)
    rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient]
    exact h.action.fderiv_invariant hV (fun z hz => (act_mem hb h hz v).2) hx hsd n
  have k1 := fderiv_chart hb h ht u (1, 0) v
  have k2 := fderiv_chart hb h ht u (0, 1) v
  have T := triple_map L (gradient s (X t u)) (fderiv ℝ (X t) u (1, 0))
    (fderiv ℝ (X t) u (0, 1))
  rw [k1, k2] at T
  simp only [chart_fderiv_val hF hX] at T
  rw [hy', cross_frameField_frameField (hF.tangent y hyV) (hF.nonzero y hyV),
    cross_frameField_frameField (hF.tangent _ hx) (hF.nonzero _ hx),
    real_inner_smul_right, real_inner_smul_right, real_inner_comm, hlab] at T
  have hΔ := chart_det_ne_zero hF hX (chart_rows hX).1 (chart_rows hX).2
  have hn : inner ℝ (gradient s (X t u)) (gradient s (X t u)) ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]
    exact pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.regular _ hx))
  have hFx : ‖B (X t u)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.nonzero _ hx))
  have hFy : ‖B y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hF.nonzero _ hyV))
  have hΔ' : bval B (X t) (1, 0) * cval B s (X t) (0, 1) -
      bval B (X t) (0, 1) * cval B s (X t) (1, 0) ≠ 0 := by
    simpa [bval, cval] using hΔ
  unfold strengthSq
  rw [eq_div_iff hFy]
  field_simp at T
  rw [div_eq_div_iff hFy hFx] at T
  linarith

end Translation

end QS.Translation
