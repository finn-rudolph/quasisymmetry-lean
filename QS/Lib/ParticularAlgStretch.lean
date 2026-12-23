module

public import QS.Lib.ParticularAlgBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}

namespace Stretch


def Y (k p T : Germ) := k^2/(4*Tilt.norm p T)

variable (r : Forced k n x p T i b pp d f H)

theorem num (D : Derivation ℂ Germ Germ) (n : ℕ) [n.AtLeastTwo] :
    D (OfNat.ofNat n) = 0 := D.map_natCast n

include r

theorem rate : relative (x-p) k = -k := by
  rw [relative_apply,r.Dk,div_eq_iff (sub_ne_zero.mpr (sub_ne_zero.mp r.hs).symm)]
  ring

theorem Yrate :
    relative (x-p) (Y k p T) = -2*Y k p T*(Y k p T+1) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hg : relative (x-p) (Tilt.norm p T) = k^2/2 := by
    rw [relative_apply,(r.forced_rates r.rH.fixed.D r.G).DG,
      div_eq_iff (sub_ne_zero.mpr (sub_ne_zero.mp r.hs).symm)]
    ring
  have hn := r.hg
  rw [Y,Derivation.leibniz_div,Origin.d_sq,Derivation.leibniz,rate r,hg,
    num,smul_zero,add_zero]
  simp only [smul_eq_mul]
  field_simp
  ring

theorem impossible :
    12*k⁻¹^2*Tilt.norm p T*(Y k p T)^2*(1+14*Y k p T+16*(Y k p T)^2) ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hk := r.hk.ne_zero
  have hg := r.hg
  have hn : Y k p T ≠ 0 := div_ne_zero (pow_ne_zero 2 hk) (mul_ne_zero (by norm_num) hg)
  apply mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (inv_ne_zero hk))) hg) (pow_ne_zero _ hn))
  intro he
  have hy : Y k p T+1 ≠ 0 := by
    intro h
    have hf : (3:Germ) = 0 := by linear_combination he - (16*Y k p T-2)*h
    norm_num at hf
  have hd := congrArg (relative (x-p)) he
  simp only [map_add,Derivation.map_one_eq_zero,Derivation.leibniz,Origin.d_sq,
    num (relative (x-p)) 14,num (relative (x-p)) 16,smul_eq_mul,Yrate r,map_zero] at hd
  have hw : 14+32*Y k p T = 0 := by
    apply (mul_eq_zero.mp (show (14+32*Y k p T)*(-2*Y k p T*(Y k p T+1)) = 0 from by
      linear_combination hd)).resolve_right
    exact mul_ne_zero (mul_ne_zero (by norm_num) hn) hy
  have hz : (132:Germ) = 0 := by linear_combination (14+32*Y k p T)*hw-64*he
  norm_num at hz

end Stretch

end

end QS.ParticularAlg.Signed
