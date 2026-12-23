module

public import QS.Proofs.DefiniteChartInverse
public import QS.Lib.RankDiskFrameJet
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Local calculus on the section. We shrink only the disk, keeping the whole action orbit. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Set Topology DefiniteDisk.Chart
open scoped ContDiff

noncomputable section

abbrev Plane := ℝ × ℝ
abbrev Cover := ℝ × Plane

def X : Plane := (1, 0)
def Y : Plane := (0, 1)

def det (u v : Plane) := u.1 * v.2 - u.2 * v.1

def jac (T : Plane → Plane) (z : Plane) :=
  det (fderiv ℝ T z X) (fderiv ℝ T z Y)

def part (v : Plane) (f : Plane → ℝ) (z : Plane) := fderiv ℝ f z v

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def Smooth (f : E → F) : Prop := ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f z

theorem Smooth.zero {f : E → F} (h : Smooth f) : ContDiffAt ℝ ∞ f 0 :=
  Filter.Eventually.self_of_nhds h

theorem Smooth.diff {f : E → F} (h : Smooth f) : DifferentiableAt ℝ f 0 :=
  h.zero.differentiableAt (by simp)

theorem Smooth.tend {f : E → F} (h : Smooth f) (hf : f 0 = 0) :
    Tendsto f (𝓝 0) (𝓝 0) := by simpa only [hf] using h.zero.continuousAt.tendsto

theorem Smooth.comp {f : F → G} {g : E → F} (hf : Smooth f) (hg : Smooth g)
    (h0 : g 0 = 0) : Smooth (f ∘ g) := by
  filter_upwards [hg, (hg.tend h0).eventually hf] with z hz h
  exact h.comp z hz

theorem Smooth.on_disc {f : Plane → F} (h : Smooth f) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ f (disc r) := by
  obtain ⟨r, hr, hsub⟩ := small_disc h
  exact ⟨r, hr, fun _ hz => (hsub _ hz).contDiffWithinAt⟩

theorem smooth_of_disc {f : Plane → F} {r : ℝ} (hr : 0 < r)
    (h : ContDiffOn ℝ ∞ f (disc r)) : Smooth f :=
  eventually_of_mem ((open_disc _).mem_nhds (zero_disc hr)) fun _ hz =>
    h.contDiffAt ((open_disc _).mem_nhds hz)

theorem Smooth.der {f : E → F} (h : Smooth f) : Smooth (fderiv ℝ f) :=
  Filter.Eventually.mono h fun _ hz => hz.fderiv_right (by simp)

theorem Smooth.dp {f : Plane → ℝ} (h : Smooth f) (v : Plane) : Smooth (part v f) :=
  Filter.Eventually.mono h.der fun _ hz => hz.clm_apply contDiffAt_const

theorem decomp (z : Plane) : z = z.1 • X + z.2 • Y := by ext <;> simp [X,Y]

theorem lin (L : Plane →L[ℝ] F) (z : Plane) : L z = z.1 • L X + z.2 • L Y := by
  conv => lhs; rw [decomp z, map_add, map_smul, map_smul]

theorem det_map (L : Plane →L[ℝ] Plane) (z w : Plane) :
    det (L z) (L w) = det (L X) (L Y) * det z w := by
  rw [lin L z, lin L w]
  simp only [det, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem det_XY : det X Y = 1 := by norm_num [det, X, Y]

theorem det_inj {L : Plane →L[ℝ] Plane} (h : det (L X) (L Y) ≠ 0) :
    Function.Injective L := by
  intro u v he
  have eq (w : Plane) : det u w = det v w :=
    mul_left_cancel₀ h (by rw [← det_map, ← det_map, he])
  exact Prod.ext (by simpa [det, Y] using eq Y) (by simpa [det, X] using eq X)

theorem jac_comp {T S : Plane → Plane} {z : Plane}
    (hT : DifferentiableAt ℝ T (S z)) (hS : DifferentiableAt ℝ S z) :
    jac (T ∘ S) z = jac T (S z) * jac S z := by
  unfold jac
  rw [fderiv_comp _ hT hS, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, det_map]

theorem inverse {T : Plane → Plane} (ht : Smooth T) (h0 : T 0 = 0)
    (hi : Function.Injective (fderiv ℝ T 0)) :
    ∃ G : Plane → Plane, Smooth G ∧ G 0 = 0 ∧ (T ∘ G) =ᶠ[𝓝 0] id := by
  obtain ⟨r,hr,h⟩ := ht.on_disc
  obtain ⟨δ,G,hδ,hG⟩ := exists_inverse hr h h0 hi
  exact ⟨G, smooth_of_disc hδ hG.smooth, hG.zero,
    eventually_of_mem ((open_disc _).mem_nhds (zero_disc hδ)) hG.right⟩

theorem jac_inverse {T G : Plane → Plane} (ht : Smooth T) (hg : Smooth G) (h0 : G 0 = 0)
    (he : (T ∘ G) =ᶠ[𝓝 0] id) : ∀ᶠ z in 𝓝 0, jac T (G z) * jac G z = 1 := by
  filter_upwards [hg, (hg.tend h0).eventually ht, he.eventuallyEq_nhds] with z hz h hE
  rw [← jac_comp (h.differentiableAt (by simp)) (hz.differentiableAt (by simp))]
  unfold jac
  rw [hE.fderiv_eq, fderiv_id]
  exact det_XY

theorem smooth_jac {T : Plane → Plane} (h : Smooth T) : Smooth (jac T) := by
  filter_upwards [h.der] with z hz
  have hx := hz.clm_apply (contDiffAt_const (c := X))
  have hy := hz.clm_apply (contDiffAt_const (c := Y))
  exact (hx.fst.mul hy.snd).sub (hx.snd.mul hy.fst)

theorem part_part {f : Plane → ℝ} {z : Plane} (hf : ContDiffAt ℝ ∞ f z) (u v : Plane) :
    part u (part v f) z = fderiv ℝ (fderiv ℝ f) z u v := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  unfold part
  rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const v z)).fderiv]
  simp

theorem commute {f : Plane → ℝ} {z : Plane} (hf : ContDiffAt ℝ ∞ f z) (u v : Plane) :
    part u (part v f) z = part v (part u f) z := by
  rw [part_part hf, part_part hf]
  exact hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField]) u v

end
end QS.RankDisk.Gauge
