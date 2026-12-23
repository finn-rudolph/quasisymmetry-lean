module

public import QS.Proofs.CoreZeroGainComplex
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Compare a complex signal with its two real components. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

def weight (f g : Sig) : Sig := fun v => |f v|+|g v|
def sizeC (F : CSig) : Sig := fun v => ‖F v‖

variable {a f g : Sig} {F : CSig}

theorem posW (f g) : 0 ≤ weight f g := fun _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem posC (F) : 0 ≤ sizeC F := fun _ => norm_nonneg _
theorem fstW (f g) : f =O[sweep] weight f g :=
  smaller fun _ => le_add_of_nonneg_right (abs_nonneg _)
theorem sndW (f g) : g =O[sweep] weight f g :=
  smaller fun _ => le_add_of_nonneg_left (abs_nonneg _)

theorem weight_of (h : f =O[sweep] a) (k : g =O[sweep] a) : weight f g =O[sweep] a := by
  have p : (fun v => |f v|) =O[sweep] a := by simpa only [Real.norm_eq_abs] using h.norm_left
  have q : (fun v => |g v|) =O[sweep] a := by simpa only [Real.norm_eq_abs] using k.norm_left
  exact p.add q

theorem re_cost (F) : re F =O[sweep] sizeC F := smaller fun _ => Complex.abs_re_le_norm _
theorem im_cost (F) : im F =O[sweep] sizeC F := smaller fun _ => Complex.abs_im_le_norm _

theorem complex_cost (h : re F =O[sweep] a) (k : im F =O[sweep] a) :
    sizeC F =O[sweep] a := (under (posC F)
  (show sizeC F ≤ weight (re F) (im F) from fun _ => Complex.norm_le_abs_re_add_abs_im _)).trans
    (weight_of h k)

theorem unhalf (h : (half*f) =O[sweep] a) : f =O[sweep] a := by
  have e : f = half*f+half*f := by rw [← add_mul,half_add,one_mul]
  rw [e]; exact h.add h

theorem cost_neg (h : (0-f) =O[sweep] a) : f =O[sweep] a := by
  rw [zero_sub] at h
  simpa only [Pi.neg_apply,neg_neg] using! h.neg_left

end
end QS.CoreZero.Orbit
