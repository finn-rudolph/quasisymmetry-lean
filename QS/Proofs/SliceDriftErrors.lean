module

public import QS.Proofs.SliceDriftLink
public import QS.Proofs.SliceDriftStrip
public import QS.Proofs.SliceDriftDisk
import QS.Lib.RankDiskReconstructComp
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform error bounds for the actual filling. From RelativeBounds
only order zero with n = 1 is required. The D derivative of the multiplier
is controlled by transport, and the remaining D derivatives follow by
ideal stability. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open Filter Set Topology RankOne
open scoped ContDiff

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (hd : IsStrengthDisk U B p d)

def cost (d : Disk) := sizeSq (H d) (b d) (u d) (T d (b d)) (T d (u d))

def small : Ideal (Fn d) := (strip hd.radius_pos hd.g_pos).small (cost d)
def err : Ideal (Fn d) := stablePart (D d) (small hd)
def contact : Ideal (Fn d) := prolong (T d) (err hd)

theorem base_mem : b d ∈ contact hd ∧ u d ∈ contact hd :=
  Surface.Ready.base_errors (surface hd) (strip hd.radius_pos hd.g_pos) (H d)

theorem x_mem : x d ∈ contact hd := by
  have hx : x d ∈ small hd := by
    refine ⟨0,le_rfl,?_⟩
    filter_upwards [(times_open d).mem_nhds (times_zero hd.radius_pos)] with y hy l _
    change sample hd.radius_pos y l (x d) ^ 2 ≤ 0 * _
    rw [sample_eq _ _ hy,eval_x,zero_mul]
    exact le_of_eq (zero_pow (by decide : 2 ≠ 0))
  exact ⟨stable_const hx (D_base _ _),by rw [Tx]; exact zero_mem _⟩

include hd in
theorem H_tendsto : Tendsto (fun y : ℝ => d.H (0,y)) (𝓝 0) (𝓝[Ico 0 d.δ] 0) := by
  have hb : (0 : ℝ × ℝ) ∈ d.base := times_zero hd.radius_pos
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have hc := hd.H_smooth.continuousOn.continuousAt ((base_open d).mem_nhds hb)
    conv_rhs => rw [← hd.H_zero]
    exact hc.tendsto.comp (show Tendsto (fun y : ℝ => ((0 : ℝ),y)) (𝓝 0) (𝓝 (0 : ℝ × ℝ)) from
      (continuous_const.prodMk continuous_id).continuousAt)
  · filter_upwards [(times_open d).mem_nhds (times_zero hd.radius_pos)] with y hy
    exact hd.H_range _ hy

theorem prof_small {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 d.δ)) :
    prof d f - scalar d (f 0) ∈ small hd := by
  have h0 : (0 : ℝ) ∈ Ico 0 d.δ := ⟨le_rfl,hd.endpoint_pos⟩
  obtain ⟨C,hC,hf'⟩ := ((hf.differentiableOn (by simp)) 0 h0).isBigO_sub.exists_pos
  refine ⟨C^2,sq_nonneg _,?_⟩
  filter_upwards [(times_open d).mem_nhds (times_zero hd.radius_pos),
    (H_tendsto hd).eventually hf'.bound] with y hy h l _
  change |f (d.H (0,y)) - f 0| ≤ C * |d.H (0,y) - 0| at h
  rw [sub_zero] at h
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,sq_abs] at he
  change sample hd.radius_pos y l (prof d f - scalar d (f 0)) ^ 2 ≤ C^2 * sample hd.radius_pos y l (cost d)
  rw [sample_eq _ _ hy,sample_eq _ _ hy,map_sub,eval_prof hd hf,eval_scalar]
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  let z : d.domain := ⟨(l,0,y), trivial,hy⟩
  change d.H z.val.2 ^ 2 ≤ eval z (cost d)
  simp only [cost,sizeSq,map_add,map_pow,eval_H hd]
  linarith only [sq_nonneg (eval z (b d)),sq_nonneg (eval z (u d)),
    sq_nonneg (eval z (T d (b d))),sq_nonneg (eval z (T d (u d)))]

theorem prof_mem {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 d.δ)) :
    prof d f - scalar d (f 0) ∈ contact hd := by
  refine ⟨stable_const (prof_small hd hf) ?_,?_⟩
  · rw [map_sub,prof,D_base,D,delta_scalar,sub_zero]
  · rw [map_sub,T,delta_prof hd hf,delta_scalar,sub_zero]
    exact (err hd).mul_mem_left _ (base_mem hd).2.1

theorem a_mem : prof d d.a - 1 ∈ contact hd := by
  have h := prof_mem hd hd.pairing_smooth
  rwa [hd.pairing_unit,scalar_one] at h

theorem q_mem : q d - 1 ∈ contact hd := by
  have he : q d - 1 = -(Λ d * (x d*b d + t d*u d)) - (prof d d.a - 1)*q d := by
    linear_combination normalized hd
  rw [he]
  exact sub_mem (neg_mem ((contact hd).mul_mem_left _ (add_mem
    ((contact hd).mul_mem_left _ (base_mem hd).1) ((contact hd).mul_mem_left _ (base_mem hd).2))))
    ((contact hd).mul_mem_right _ (a_mem hd))

theorem rho_small : rho hd ∈ small hd := by
  obtain ⟨r,C,hr,_,hC,h⟩ := hd.bounds 0 1
  refine ⟨2*C^2,by positivity,?_⟩
  filter_upwards [(times_open d).mem_nhds (times_zero hd.radius_pos),
    (isOpen_lt (by fun_prop : Continuous (fun y : ℝ => (0:ℝ)^2 + y^2)) continuous_const).mem_nhds
      (show (0:ℝ) ∈ {y | (0:ℝ)^2+y^2 < r^2} by simpa using sq_pos_of_pos hr)] with y hy he l _
  have hb := h l (0,y) he
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,pow_one] at hb
  have hk := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs,mul_pow] at hk
  change sample hd.radius_pos y l (rho hd) ^ 2 ≤ 2*C^2*sample hd.radius_pos y l (cost d)
  rw [sample_eq _ _ hy,sample_eq _ _ hy,rho,eval_lift]
  let z : d.domain := ⟨(l,0,y),trivial,hy⟩
  refine hk.trans ?_
  rw [mul_comm 2,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  change (|d.Hx z.val.2| + |d.Hy z.val.2|)^2 ≤ 2*eval z (cost d)
  simp only [cost,sizeSq,map_add,map_pow,eval_b hd,eval_u hd]
  have ha := sq_nonneg (|d.Hx z.val.2| - |d.Hy z.val.2|)
  rw [sub_sq,sq_abs,sq_abs] at ha
  rw [add_sq,sq_abs,sq_abs]
  linarith only [ha,sq_nonneg (eval z (H d)),sq_nonneg (eval z (T d (b d))),
    sq_nonneg (eval z (T d (u d))),sq_nonneg (d.Hx z.val.2),sq_nonneg (d.Hy z.val.2)]

theorem transport : q d*D d (rho hd) = u d*F d (rho hd) - b d*T d (rho hd) := by
  apply ext
  intro l
  have he := hd.transported _ l.property
  have hv : d.Y l.val.2 = d.q l.val.2 • ((1,0,0) : Space) -
      d.Hy l.val.2 • ((0,1,0) : Space) + d.Hx l.val.2 • ((0,0,1) : Space) := by
    ext <;> simp [Disk.Y]
  rw [hv,map_add,map_sub,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul,smul_eq_mul] at he
  have hr (v : Space) : eval l (delta d v (rho hd)) = fderiv ℝ d.ρ l v :=
    eval_delta_of (f := d.ρ) (fun _ => rfl) _ _
  simp only [map_sub,map_mul,q,eval_base hd.speed_smooth,eval_b hd,eval_u hd,D,F,T,hr]
  linear_combination he

theorem rho_mem : rho hd ∈ err hd := by
  apply stable_step (rho_small hd)
  have h : D d (rho hd) = (u d*F d (rho hd) - b d*T d (rho hd)) -
      (q d-1)*D d (rho hd) := by linear_combination transport hd
  rw [h]
  exact sub_mem (sub_mem ((err hd).mul_mem_right _ (base_mem hd).2.1)
    ((err hd).mul_mem_right _ (base_mem hd).1.1)) ((err hd).mul_mem_right _ (q_mem hd).1)

end

end QS.SliceDrift.Chart
