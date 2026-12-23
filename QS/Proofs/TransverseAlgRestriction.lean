module

public import QS.Proofs.TransverseAlgBook
public import QS.Proofs.TransverseAlgResonance
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The logarithmic and ordinary parts of the profile obstruction. Solve the two exceptional cases
over the reals. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

variable [CharZero F] [Algebra ℂ F] [Algebra ℝ F] [IsScalarTower ℝ ℂ F]
  [CharZero F⸨X⸩] {w : Frame F} {c : Profile}

namespace Book

variable (b : Book c (w.u.coeff 1) (w.v.coeff 2) (w.u.coeff 3) (w.u.coeff 4))
include b

theorem n :
    algebraMap ℝ F (defect c) *
      (algebraMap ℝ F (9*c.I - 3*c.P) + w.u.coeff 1) = 0 := by
  have n := b.N4
  have m := b.M5
  simp only [n4,m5,defect,map_sub,map_add,map_div₀,map_mul,map_ofNat,map_pow,
    map_one,map_neg] at n m ⊢
  linear_combination 15*n/32 - m/2

theorem off (ep : c.P = 3*c.I) (et : w.u.coeff 1 = 0)
    (ec : 34*profile c + 16*c.higher 2 2 + 16 = 0) :
    512*(profile c)^2 + 1415*profile c + 1008 = 0 := by
  have hq : c.higher 2 2 = -(34*profile c+16)/16 := by linarith
  have l := b.L6
  apply (algebraMap ℝ F).injective
  rw [map_zero]
  simp only [l6,ep,et,hq,map_sub,map_add,map_div₀,map_mul,map_ofNat,map_pow,
    map_one,map_neg] at l ⊢
  linear_combination 75*l

theorem on_locus (e : defect c = 0) : profile c * (8*profile c + 7) = 0 := by
  have hq : c.higher 2 2 = (4-9*profile c)/8 := by unfold defect at e; linarith
  have l := b.L6
  apply (algebraMap ℝ F).injective
  rw [map_zero]
  simp only [l6,hq,map_sub,map_add,map_div₀,map_mul,map_ofNat,map_pow,map_one,map_neg] at l ⊢
  linear_combination 15*l

variable (s : Initial w c)
include s

theorem m :
    algebraMap ℝ F (defect c) *
      (algebraMap ℝ F (3*c.I - c.P) + w.u.coeff 1) = 0 := by
  have l := congrArg w.L b.M5
  simp only [m5,map_add,map_zero,w.L.leibniz,w.L.leibniz_pow,w.first.2.2,s.v₂,
    s.u₃,log_real,smul_zero,smul_eq_mul,mul_zero,add_zero,zero_add] at l
  simp only [map_sub,map_mul,map_neg,map_ofNat] at l ⊢
  linear_combination l/12

theorem j : defect c * (34*profile c + 16*c.higher 2 2 + 16) = 0 := by
  have l := congrArg w.L b.J7
  simp only [j7,map_add,map_zero,w.L.leibniz,w.L.leibniz_pow,w.first.2.2,s.v₂,
    s.u₃,log_real,smul_zero,smul_eq_mul,mul_zero,add_zero,zero_add] at l
  apply (algebraMap ℝ F).injective
  rw [map_zero]
  simp only [map_sub,map_mul,map_add,map_ofNat,map_one,map_neg,map_div₀] at l ⊢
  linear_combination l

theorem second : Second w c :=
  ⟨s.flat,b.n,b.m s,b.j s,fun _ => b.off,b.on_locus⟩

end Book

end

end QS.RankTransverse.V.Fast
