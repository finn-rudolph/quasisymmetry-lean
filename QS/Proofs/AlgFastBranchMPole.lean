module

public import QS.Proofs.AlgFastBranchMExtract
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The pressure term W on the section and its logarithmic rate.
This computation does not divide by W or by the profile parameter. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

namespace Polar

variable (w : Polar)

def kick := w.coef*w.n^2*(1-w.ell^2)+2*w.n*w.c*w.v

theorem kick_eq (hp : w.p ≠ 0) :
    (w.D w.x-(w.x-w.L)*w.x)*w.k^2 = w.kick := by
  have h : w.D w.x = (w.x-w.L)*w.x + w.c^2*Tilt.W w.k w.n w.T := by
    rw [x,w.D.leibniz,smul_eq_mul,smul_eq_mul,w.dc hp,w.apply w.X,w.dx,L]
    ring
  rw [h,add_sub_cancel_left,kick,← w.coefficient hp,ell,v,Tilt.W]
  have hk := inv_mul_cancel₀ w.hk.ne_zero
  linear_combination 2*w.c^2*w.n*w.T*(w.k⁻¹*w.k+1)*hk

theorem DW (hp : w.p ≠ 0) (d : ℕ → ℂ) :
    w.D (w.W d) = (4-2*w.a-4*w.L-w.x)*w.W d+
      w.c*(3*w.coeffW d*w.x^2*w.Y*w.kick) := by
  have hc : w.D (w.coeffW d) = 0 := by rw [w.coeff_const,w.D.map_algebraMap]
  have hk : w.D w.k = w.k*(1-w.x) := by
    rw [w.apply w.k,w.dk,x]
    linear_combination w.k*w.cp hp
  have hdx := w.kick_eq hp
  unfold W
  simp only [show w.x^3 = w.x*w.x*w.x from by ring,pow_two,w.D.leibniz,smul_eq_mul,hc,hk,
    w.dc hp,w.dy hp,L]
  unfold L at hdx
  linear_combination 3*w.c*w.coeffW d*w.x^2*w.Y*hdx

end Polar

namespace Signed

variable {w : Polar} {u : Signed w} (f : u.Regular)

theorem Regular.pressure (d : ℕ → ℂ) (h : Cert.eval (w.input d) Rows.Mrow = 0) :
    ∃ W i j k l : u.horizon,
      W = -f.remainder + u.c₀*i + u.ℓ*j + u.x₀*u.y₀*k ∧
      f.δ W = (4-2*u.a₀-4*u.rate₀-u.x₀)*W+u.c₀*l := by
  obtain ⟨i,j,k,hh⟩ := f.W_eq d h
  let W := -f.remainder + u.c₀*i + u.ℓ*j + u.x₀*u.y₀*k
  have hn := f.n
  have hk : w.kick ∈ u.horizon := add_mem
    (mul_mem (mul_mem (mul_mem u.y₀.property u.hU) (pow_mem hn 2))
      (sub_mem (one_mem _) (pow_mem u.ℓ.property 2)))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) hn) u.c₀.property) u.hv)
  have hc : w.coeffW d ∈ u.horizon := by rw [w.coeff_const]; exact u.horizon.algebraMap_mem _
  have hl : 3*w.coeffW d*w.x^2*w.Y*w.kick ∈ u.horizon :=
    mul_mem (mul_mem (mul_mem (mul_mem (ofNat_mem _ 3) hc) (pow_mem u.x₀.property 2))
      u.y₀.property) hk
  refine ⟨W,i,j,k,⟨_,hl⟩,rfl,Subtype.ext ?_⟩
  change w.D W.val = (4-2*w.a-4*u.rate₀.val-w.x)*W.val+w.c*_
  change w.W d = W.val at hh
  rw [← hh,← Regular.L_val]
  exact w.DW u.hp d

end Signed

end

end QS.ParticularAlg.Fast.Branch
