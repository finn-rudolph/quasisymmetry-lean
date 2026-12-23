module

public import QS.Proofs.FlatFrontierTransport
public import QS.Proofs.FlatFrontierMarked
import QS.Proofs.JointBoozerActionVector
import QS.Proofs.JointBoozerLocal
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.LinearCombination

/-! Resolve the straight vector B/|B|² in the integral basis (k,Z).
The transverse coefficient cannot vanish because B × Z is a nonzero gradient. -/

@[expose] public section

namespace QS.FrontierMarked

open Set Filter Topology JointBoozer FlatCollar FrontierJets Translation RegularAction
open scoped ContDiff

noncomputable section

def Y (d : FlatCollar) (x : E3) := (strengthSq d.B x)⁻¹ • d.B x
def pitchA (d : FlatCollar) (t : ℝ) :=
  ((d.M : ℝ) * FrontierJets.A d t - d.N * FrontierJets.B d t) / rowDet d.B d.s (d.X t)
def pitchB (d : FlatCollar) (k : ℤ × ℤ) (t : ℝ) :=
  ((k.1 : ℝ) * FrontierJets.B d t - k.2 * FrontierJets.A d t) / rowDet d.B d.s (d.X t)
def pitchQ (d : FlatCollar) (k : ℤ × ℤ) (t : ℝ) := pitchB d k t / pitchA d t

end

variable {d : FlatCollar} (hv : d.Valid)
include hv

theorem axis_eq {t} (ht : t ∈ d.I) (k : ℤ × ℤ) (u : ℝ × ℝ) :
    fderiv ℝ (d.X t) u (intVec k) = axis d k (d.X t u) := by
  have hc := hv.frontier.translation.family.chart t ht
  rw [chart_fderiv_val (frameHyp_of_band hv.frontier.band) hc, axis, (chart_mem hc u).2]
  rfl

theorem smooth_Y : ContDiffOn ℝ ∞ (Y d) d.V := by
  have h := hv.frontier.band.equilibrium
  have hs : ContDiffOn ℝ ∞ (strengthSq d.B) d.V := h.field_smooth.norm_sq ℝ
  exact (hs.inv fun x hx => pow_ne_zero 2 (norm_ne_zero_iff.mpr (h.nonzero x hx))).smul
    h.field_smooth

theorem radial_diff {x : E3} (hx : x ∈ d.V) (v : E3) :
    fderiv ℝ d.Ψ x v = d.w (d.s x) * fderiv ℝ d.s x v := by
  obtain ⟨p,-,hp,he⟩ := hv.radial
  have hl := hv.frontier.band.label
  have hd := (hl.smooth.contDiffAt (hl.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have he' : d.Ψ =ᶠ[𝓝 x] p ∘ d.s := (hl.isOpen.eventually_mem hx).mono fun y hy => he y hy
  rw [he'.fderiv_eq,((hp _ (mem_I hv.frontier.band hx)).comp_hasFDerivAt x hd.hasFDerivAt).fderiv]
  rfl

theorem cross_Y_ne {x : E3} (hx : x ∈ d.V) : cross (Y d x) (d.Z x) ≠ 0 := by
  have hl := hv.frontier.band
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hl.equilibrium.nonzero x hx))
  have hg : gradient d.Ψ x = d.w (d.s x) • gradient d.s x := by
    apply ext_inner_right ℝ
    intro w
    rw [real_inner_smul_left,← fderiv_eq_inner_gradient,← fderiv_eq_inner_gradient,radial_diff hv hx]
  rw [Y,cross_smul_left',← hv.primitive.gradient_eq x hx,hg]
  exact smul_ne_zero (inv_ne_zero hn)
    (smul_ne_zero (hv.positive _ (mem_I hl hx)).ne' (hl.label.regular _ hx))

theorem smooth_det {t} (ht : t ∈ d.I) :
    ContDiffAt ℝ ∞ (fun z => rowDet d.B d.s (d.X z)) t := by
  have hL := hv.frontier.band
  have hF := frameHyp_of_band hL
  have hX := hv.frontier.translation.family
  have hc := contDiffAt_rowC hF hL.label.interval_open hX ht
  have hb := contDiffAt_rowB hF hL.label.interval_open hX ht
  exact ((hb _).mul (hc _)).sub ((hb _).mul (hc _))

theorem pitchA_smooth {t} (ht : t ∈ d.I) : ContDiffAt ℝ ∞ (pitchA d) t := by
  have hU := hv.frontier.band.label.interval_open.mem_nhds ht
  exact ((contDiffAt_const.mul ((smooth_A hv).contDiffAt hU)).sub
    (contDiffAt_const.mul ((smooth_B hv).contDiffAt hU))).div (smooth_det hv ht)
      (rowDet_ne_zero (frameHyp_of_band hv.frontier.band) (hv.frontier.translation.family.chart _ ht))

theorem pitchB_smooth (k) {t} (ht : t ∈ d.I) : ContDiffAt ℝ ∞ (pitchB d k) t := by
  have hU := hv.frontier.band.label.interval_open.mem_nhds ht
  exact ((contDiffAt_const.mul ((smooth_B hv).contDiffAt hU)).sub
    (contDiffAt_const.mul ((smooth_A hv).contDiffAt hU))).div (smooth_det hv ht)
      (rowDet_ne_zero (frameHyp_of_band hv.frontier.band) (hv.frontier.translation.family.chart _ ht))

variable {k : ℤ × ℤ} (hk : d.IsComplement k)
include hk

theorem pitch_angle {t} (ht : t ∈ d.I) :
    pitchA d t • intVec k + pitchB d k t • d.zDir = angleStep d.B d.s (d.X t) (1,0) := by
  have hdet : (k.1 : ℝ) * d.M - k.2 * d.N = 1 := by unfold IsComplement at hk; exact_mod_cast hk
  have hn := rowDet_ne_zero (frameHyp_of_band hv.frontier.band) (hv.frontier.translation.family.chart _ ht)
  apply smul_right_injective (M := ℝ × ℝ) hn
  dsimp only
  rw [← angle_step hv ht,smul_add,smul_smul,smul_smul,pitchA,pitchB,mul_div_cancel₀ _ hn,
    mul_div_cancel₀ _ hn]
  ext <;> simp only [intVec,zDir,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  · linear_combination FrontierJets.A d t * hdet
  · linear_combination FrontierJets.B d t * hdet

theorem Y_eq {x} (hx : x ∈ d.V) : Y d x =
    pitchA d (d.s x) • axis d k x + pitchB d k (d.s x) • d.Z x := by
  obtain ⟨t,ht,u,rfl⟩ := exists_chart hv.frontier.band hv.frontier.translation.family hx
  have hc := hv.frontier.translation.family.chart t ht
  rw [(chart_mem hc u).2,← axis_eq hv ht,(orbit_vec hv.frontier.translation ht u).1]
  change Y d (d.X t u) = _ + pitchB d k t • fderiv ℝ (d.X t) u d.zDir
  rw [← map_smul,← map_smul,← map_add,pitch_angle hv hk ht,
    fderiv_angleStep (frameHyp_of_band hv.frontier.band) hc]
  simp [Y,strengthSq,frameField]

theorem independent {x} (hx : x ∈ d.V) : cross (axis d k x) (d.Z x) ≠ 0 := by
  have h := cross_Y_ne hv hx
  rw [Y_eq hv hk hx,cross_add_left',cross_smul_left',cross_smul_left',
    cross_self_eq_zero,smul_zero,add_zero] at h
  exact fun he => h (by rw [he,smul_zero])

theorem pitchA_ne {t} (ht : t ∈ d.I) : pitchA d t ≠ 0 := by
  have hx := chart_mem (hv.frontier.translation.family.chart t ht) 0
  have h := cross_Y_ne hv hx.1
  rw [Y_eq hv hk hx.1,hx.2,cross_add_left',cross_smul_left',cross_smul_left',
    cross_self_eq_zero,smul_zero,add_zero] at h
  exact fun he => h (by rw [he,zero_smul])

theorem profile : d.IsShearProfile k (pitchA d) (pitchQ d k) := by
  intro t ht u
  rw [smul_add,smul_smul,pitchQ,mul_div_cancel₀ _ (pitchA_ne hv hk ht),
    pitch_angle hv hk ht,fderiv_angleStep (frameHyp_of_band hv.frontier.band)
      (hv.frontier.translation.family.chart _ ht)]
  simp [frameField,strengthSq]

end QS.FrontierMarked
