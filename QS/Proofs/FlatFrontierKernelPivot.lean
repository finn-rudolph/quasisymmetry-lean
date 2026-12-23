module

public import QS.Proofs.FlatFrontierKernelBlock
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Invertibility of the reduced leading rows off the turns from the same real two-coordinate
determinant as in the full system. -/

public section

namespace QS.FrontierRows.Kernel

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed

variable {R : Kernel} {d : FlatCollar} {ε : ℝ} {s u : Plane → ℝ}
  (h : Regular R d ε) (hl : Leading R d ε s u) (hv : d.Valid) (c : Shell d)

include h hl hv c

theorem pivot {W : Model} (hw : ∀ i z, W.a i z = R.row d false i.val z) : Pivot W d := by
  intro m hm
  have ht : radialT d m ≠ 0 := by
    intro ht
    apply hm
    change radialT d m / _ = 0
    rw [ht,zero_div]
  have hs : s (0,m) ≠ 0 := by rw [hl.axis]; exact mul_ne_zero (onAxis_ne hv c _) ht
  obtain ⟨p,hp,a,ha,he⟩ := scaled hl (y := (0,m)) ⟨le_rfl,h.width.1.le⟩
  have hn := (abs_pos.mpr hs).trans_le ha
  have hp' : p ≠ 0 := norm_pos_iff.mp (by rw [hp]; norm_num)
  have he' (v : Vec) (i : Fin 6) : (W.corner (0,0,m)).mulVec v i = (R.bundle d).top (0,m) v i := by
    change W.a i.castSucc (0,0,m) ⬝ᵥ v = R.row d true i.val (0,0,m) ⬝ᵥ v
    rw [hw,same h]
    rfl
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det,← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  apply sub_eq_zero.mp
  apply central_injective hv c hp' m (central h hl _ _)
  have hx : (W.corner (0,0,m)).mulVec (v-w) = 0 := by rw [Matrix.mulVec_sub,hvw,sub_self]
  funext i
  have hi := congrFun hx i
  rw [he',he,Pi.zero_apply] at hi
  split at hi
  · exact hi
  · exact (mul_eq_zero.mp hi).resolve_left (Complex.ofReal_ne_zero.mpr hn.ne')

end QS.FrontierRows.Kernel
