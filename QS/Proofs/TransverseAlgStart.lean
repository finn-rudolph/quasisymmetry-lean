module

public import QS.Proofs.TransverseAlgWindow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Fast coefficients of the three moving coordinates. An arclength derivative raises the pole
bound by one. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F] [CharZero F⸨X⸩]
  (w : Frame F) (c : Profile)

namespace Frame

theorem log_num (n : ℕ) [n.AtLeastTwo] : w.L (OfNat.ofNat n) = 0 :=
  w.L.map_natCast n

def velocity : Four F := ⟨1,w.v.coeff 1,w.v.coeff 2,w.v.coeff 3⟩
def tilt : Four F := ⟨0,w.x.coeff 1,w.x.coeff 2,w.x.coeff 3⟩
def turn : Four F := ⟨0,w.u.coeff 1,w.u.coeff 2,w.u.coeff 3⟩

theorem v0 : Reads 0 w.v w.velocity := by
  refine (Reads.basic w.v w.regular.2.1).change ?_
  rw [w.center.2.1]
  rfl

theorem x0 : Reads 0 w.x w.tilt := by
  refine (Reads.basic w.x w.regular.1).change ?_
  rw [w.center.1]
  rfl

theorem u0 : Reads 0 w.u w.turn := by
  refine (Reads.basic w.u w.regular.2.2).change ?_
  rw [w.center.2.2]
  rfl

theorem hK : Reads 2 (w.state c).K (Four.const (-4)) := by
  refine (((Reads.num (F := F) 4).neg).mul (Reads.single_slot (-2) 1)).change ?_
  norm_num [Four.const,Four.mul]

theorem hr : Reads (-2) (w.state c).r (Four.const (-1/4)) := by
  refine (((Reads.single_slot (F := F) 2 1).neg).frac 4).change ?_
  norm_num [Four.const,Four.mul,div_eq_mul_inv]

theorem hX : Reads 1 (w.state c).X w.tilt := by
  refine ((Reads.single_slot (-1) 1).mul w.x0).change ?_
  simp [Four.const,Four.mul]

theorem hp0 : Reads 1 (w.state c).p (w.tilt.add w.velocity) := by
  refine ((Reads.single_slot (-1) 1).mul (w.x0.add w.v0)).change ?_
  simp [Four.const,Four.mul]

theorem ht0 : Reads 1 (w.state c).T w.turn := by
  refine ((Reads.single_slot (-1) 1).mul w.u0).change ?_
  simp [Four.const,Four.mul]

theorem advance {f : F⸨X⸩} {x : Four F} {m : ℤ} (h : Reads m f x) :
    Reads (1+m) ((w.state c).D f) (((Four.const (-1)).mul w.velocity).mul
      (x.diff m w.L)) := by
  have hv : Reads 1 (-single (-1:ℤ) 1*w.v) ((Four.const (-1)).mul w.velocity) := by
    refine (((Reads.single_slot (-1) 1).neg).mul w.v0).change ?_
    simp [Four.mul,Four.const]
  exact hv.mul (h.diff w.L)

theorem riccati (h : Rows w c) :
    shift w.L 1 (w.x.coeff 2) = -(w.x.coeff 1)^2 ∧
    shift w.L 2 (w.x.coeff 3) =
      -2*w.x.coeff 1*w.x.coeff 2-w.v.coeff 1*shift w.L 1 (w.x.coeff 2) := by
  have r := (w.advance c (w.hX c)).add
    (((((w.hX c).pow 2).add (((Reads.num 2).mul (w.hr c)).mul (w.ht0 c)).up.up.up).add
      (((w.hr c).pow 2).neg.drop 2)).neg)
  have t := r.vanish (by
    change (w.state c).D (w.state c).X + -((w.state c).X^2 +
        2*(w.state c).r*(w.state c).T + -((w.state c).r^2)) = 0
    rw [← sub_eq_add_neg,← sub_eq_add_neg,sub_eq_zero]
    exact h.tilt)
  obtain ⟨_,s,u⟩ := t
  simp only [Four.mul,Four.add,Four.const,Four.up,Four.pow,Four.diff,velocity,tilt,turn,
    shift,w.first.1,map_zero] at s u ⊢
  norm_num at s u ⊢
  constructor
  · linear_combination -s
  · linear_combination -u

end Frame

end

end QS.RankTransverse.V.Fast
