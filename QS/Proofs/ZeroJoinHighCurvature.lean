module

public import QS.Proofs.ZeroJoinHighPhysical
import Mathlib.Analysis.Calculus.VectorField
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! Computing the normal derivative of signed curvature by applying the
meridional bracket to the unit tangent. -/

public section
namespace QS.Meridian.High

open Set Filter Topology
open scoped ContDiff

theorem normal_deriv {f : Meridian} {U : Set E3} {x : E3} (h : f.Regular U) (hx : x ∈ U)
    {V : E3 → E3} {g : E3 → ℝ} (hV : ContDiffOn ℝ ∞ V U)
    (he : ∀ y ∈ U, V y = g y • f.N y) (w : E3) :
    inner ℝ (fderiv ℝ V x w) (f.N x) = fderiv ℝ g x w := by
  have hh : (fun y => inner ℝ (V y) (f.N y)) =ᶠ[𝓝 x] g := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy
    rw [he _ hy,real_inner_smul_left,real_inner_self_eq_norm_sq,h.norm_N hy,one_pow,mul_one]
  rw [← hh.fderiv_eq,fderiv_inner_apply ℝ (h.diff hV hx) (h.diff h.smooth_N hx),
    he x hx,real_inner_smul_left,real_inner_comm (fderiv ℝ f.N x w),
    h.deriv_unit h.smooth_N (fun _ hy => h.norm_N hy) hx,mul_zero,zero_add]

theorem curvature_X {f : Meridian} {U : Set E3} {x : E3} (h : f.Regular U) (hx : x ∈ U) :
    along f.X f.k x = along f.T (f.ℓ*f.q) x + f.ℓ x*f.k x*f.k x := by
  have hXT := VectorField.fderiv_apply_lieBracket
    (h.smooth_T.contDiffAt (h.isOpen.mem_nhds hx)) (by simp)
    (h.diff h.smooth_X hx) (h.diff h.smooth_T hx)
  rw [h.bracket_XT hx,map_smul] at hXT
  have he := congrArg (fun u => inner ℝ u (f.N x)) hXT
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ f.T) U := h.smooth_T.fderiv_of_isOpen h.isOpen (by simp)
  have hX (y) (hy : y ∈ U) : fderiv ℝ f.T y (f.X y) = (f.ℓ*f.q) y • f.N y := by
    rw [Meridian.X,map_smul,h.dT_N hy,smul_smul,Pi.mul_apply]
  simp only [inner_sub_left,real_inner_smul_left,
    normal_deriv h hx (hd.clm_apply h.smooth_T) (fun _ hy => h.dT_T hy),
    normal_deriv h hx (hd.clm_apply h.smooth_X) hX] at he
  exact eq_add_of_sub_eq' he.symm

theorem Point.Xk (b : Point 0) :
    b.X b.k = b.ell*(b.T b.q + b.k^2 + b.q^2) := by
  have he := b.rk.X.same ((b.re.mul b.rq).T.add ((b.re.mul b.rk).mul b.rk)) fun _ hx =>
    curvature_X b.reg hx
  rw [he,b.prodT,b.Te]
  ring

end QS.Meridian.High
