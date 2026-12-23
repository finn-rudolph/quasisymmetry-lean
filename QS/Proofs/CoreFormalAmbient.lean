module

public import QS.Proofs.CoreFormalProjections
public import QS.Proofs.CoreFormalRows
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries

/-! Passing from transverse scalar derivatives to full ambient Fréchet derivatives.
Since the jets vanish at every point of the core, the angular derivative
preserves vanishing order, and every constant direction costs at most one. -/

public section
namespace QS.CoreFormal.Tube
open scoped ContDiff Topology
variable {F : Tube} {f : F.S} {m : ℕ}

theorem g_ne (F : Tube) (x : E3) (hx : x ∈ F.Γ) : F.ev x F.G ≠ 0 := by
  rw [F.g_core hx]
  exact pow_ne_zero _ F.circle.2.1.ne'

theorem Ord.local_congr {g : F.S} (h : F.Ord m f) (he : F.LocalZero (g-f)) : F.Ord m g := by
  have ht := (he.ord m).add h
  rwa [sub_add_cancel] at ht

theorem Ord.direction (h : F.Ord (m+1) f) (w : E3) :
    F.Ord m (F.dl (fun _ => w) contDiff_const f) := by
  let V : F.Field := ⟨fun _ => w, contDiffOn_const⟩
  apply Ord.cancel _ F.g_ne
  have hx := (h.X (k := m) le_rfl).mul_left (F.P V)
  have hd := (h.D.mono (k := m) (by omega)).mul_left (F.T V)
  have hy := (h.Y (k := m) le_rfl).mul_left (F.G * F.Z V)
  apply ((hx.add hd).add hy).local_congr
  apply F.near
  intro x hu hn
  simp only [map_sub, map_add, map_mul, F.dl_in hu]
  exact sub_eq_zero.mpr (F.apply_field hu hn V f)

/-- Vanishing through transverse order m gives the same ambient m-th jet. -/
theorem Ord.ambient (h : F.Ord (m+1) f) {x : E3} (hx : x ∈ F.Γ) :
    iteratedFDeriv ℝ m f.val x = 0 := by
  induction m generalizing f with
  | zero =>
    have hv : f.val x = 0 := h.val (by decide) hx
    ext v
    simp [hv]
  | succ m ih =>
    ext v
    let w := v (Fin.last m)
    have he : (F.dl (fun _ => w) contDiff_const f).val =ᶠ[𝓝 x]
        (ContinuousLinearMap.apply ℝ ℝ w) ∘ (fderiv ℝ f.val) := by
      filter_upwards [F.op.mem_nhds (F.sub hx)] with y hy
      exact F.dl_in (v := fun _ => w) (hv := contDiff_const) hy f
    have hd : ContDiffAt ℝ ∞ (fderiv ℝ f.val) x :=
      ((F.smooth f).contDiffAt (F.op.mem_nhds (F.sub hx))).fderiv_right (by simp)
    have hz := ih (h.direction w)
    rw [(he.iteratedFDeriv ℝ m).eq_of_nhds,
      ContinuousLinearMap.iteratedFDeriv_comp_left _ hd (by simp)] at hz
    rw [iteratedFDeriv_succ_apply_right]
    exact DFunLike.congr_fun hz (Fin.init v)

theorem field_inner {W : F.Field} (hp : F.Ord m (F.P W)) (ht : F.Ord m (F.T W))
    (hz : F.Ord m (F.Z W)) (w : E3) :
    F.Ord m (⟨(innerSL ℝ w) ∘ W.val,
      (innerSL ℝ w).contDiff.comp_contDiffOn W.property⟩ : F.S) := by
  let V : F.Field := ⟨fun _ => w, contDiffOn_const⟩
  apply Ord.cancel _ F.g_ne
  apply (((hp.mul_right (F.P V)).add (ht.mul_right (F.T V))).add
    ((hz.mul_left F.G).mul_right (F.Z V))).local_congr
  apply F.near
  intro x _ hn
  simp only [map_sub, map_add, map_mul, F.P_eq, F.T_eq, F.Z_eq]
  change F.ev x F.G * inner ℝ w (W.val x) - (inner ℝ (F.radial x) (W.val x) *
    inner ℝ (F.radial x) w + inner ℝ (F.az x) (W.val x) * inner ℝ (F.az x) w +
    F.ev x F.G * inner ℝ F.n (W.val x) * inner ℝ F.n w) = 0
  rw [real_inner_comm (W.val x) w, ← real_inner_smul_left, F.decompose hn]
  simp only [inner_add_left, real_inner_smul_left, sub_self]

theorem field_ambient {W : F.Field} (hp : F.Ord (m+1) (F.P W))
    (ht : F.Ord (m+1) (F.T W)) (hz : F.Ord (m+1) (F.Z W)) {x : E3} (hx : x ∈ F.Γ) :
    iteratedFDeriv ℝ m W.val x = 0 := by
  ext1 v
  let w := iteratedFDeriv ℝ m W.val x v
  have h : iteratedFDeriv ℝ m ((innerSL ℝ w) ∘ W.val) x = 0 :=
    (field_inner hp ht hz w).ambient hx
  rw [ContinuousLinearMap.iteratedFDeriv_comp_left _
    (W.property.contDiffAt (F.op.mem_nhds (F.sub hx))) (by simp)] at h
  have he : inner ℝ w w = 0 := DFunLike.congr_fun h v
  exact inner_self_eq_zero.mp he

end QS.CoreFormal.Tube
