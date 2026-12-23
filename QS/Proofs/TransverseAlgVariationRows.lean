module

public import QS.Proofs.TransverseAlgVelocity
public import QS.Proofs.TransverseAlgTwist
public import QS.Proofs.TransverseAlgVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Pass from the three disk rows to the equations of the first variation. The term from
translating b by I/p cancels the same term in M. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ F} {E : R → R} {ψ : regular P →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F} {i : Fin 5}
variable {a : Data z J v} {l : Largest z v i}
variable {φ : regular a.germ →ₐ[ℝ] R} {τ : Reduction φ E}

namespace Direction

variable (s : Direction a l τ)
include s

theorem q : Jets.q s.t s.b (s.x 0) (s.x 1) s.H (s.x 4) = 0 := by
  have f := s.jets.rowQ.diff
  rw [a.state.Q,zero_div,sub_zero,zero_div] at f
  have h := f.eq (Slice.zero τ) rfl
  change -4*(1+s.t^2)*Jets.q s.t s.b (s.x 0) (s.x 1) s.H (s.r*s.c)/3 = 0 at h
  rw [s.z_eq] at h
  apply mul_left_cancel₀ s.ne
  linear_combination -3*h/4

theorem cRow : Jets.c s.t s.b (s.x 0) (s.x 1) s.U s.H s.V (s.x 4) = 0 := by
  have f := s.jets.rowC.diff
  rw [a.state.C,zero_div,sub_zero,zero_div] at f
  have h := f.eq (Slice.zero τ) rfl
  change -(1+s.t^2)*Jets.c s.t s.b (s.x 0) (s.x 1) s.U s.H s.V (s.r*s.c)/2 = 0 at h
  rw [s.z_eq] at h
  apply mul_left_cancel₀ s.ne
  linear_combination -2*h

theorem mRow : Jets.m s.t s.b (s.x 0) (s.x 1) s.U s.H s.V (s.x 4) (s.x 2) = 0 := by
  have f := s.jets.rowM.diff
  rw [a.state.M,zero_div,zero_sub,neg_div,mul_div_assoc] at f
  have g := ((Image.num τ 4).mul s.pr).mul ((Image.one τ).add s.pt.sq)
  have e := f.eq (((g.mul ((s.pb.mul s.pt).add (Image.num τ 4))).mul s.defect).neg) rfl
  change -2*s.r*(1+s.t^2)*Jets.m s.t s.b (s.x 0) (s.x 1) s.U s.H s.V
      (s.r*s.c) s.I = _ at e
  rw [s.z_eq] at e
  apply mul_left_cancel₀ (mul_ne_zero s.rn s.ne)
  unfold Jets.m at e ⊢
  linear_combination -e/2

theorem rateA : 2*s.y 1 = s.x 0 + 2*(s.t*s.b+2)*s.x 1 + (3*s.t+s.b)*s.x 4 := by
  have h := s.q
  unfold Jets.q H at h
  linear_combination -h

theorem rateS : 2*s.y 3 = s.b*s.x 0 + 4*s.b*s.x 1 +
    2*(-4*s.t^2-6*s.t*s.b-2*s.b^2)*s.x 2 +
    2*(2*s.t*s.b-2)*s.x 3 + (11*s.t*s.b+s.b^2+16)*s.x 4 := by
  have h := s.cRow
  have q := s.q
  unfold Jets.c V U at h
  unfold Jets.q at q
  linear_combination h - 4*s.rateB + (2*s.b-4*s.t)*q - 5*s.x 4*s.conic

theorem first : (-14*s.t*s.b+8*s.b^2)*s.x 0 + (-48*s.t*s.b+32*s.b^2+32)*s.x 1 +
    (-24*s.t*s.b^2-64*s.t-8*s.b^3+8*s.b)*s.x 2 + (-64*s.t-20*s.b)*s.x 3 +
    (116*s.t*s.b^2-424*s.t+36*s.b^3-222*s.b)*s.x 4 = 0 := by
  have h := s.cRow
  have m := s.mRow
  have q := s.q
  unfold Jets.c U at h
  unfold Jets.m U at m
  unfold Jets.q at q
  linear_combination -2*m - 2*s.b*h + 2*(-s.b^2+12*s.b*s.t+31*s.t^2+5)*q +
    2*(-4*s.x 2*s.b+22*s.x 4*s.b+14*s.x 1+5*s.x 0)*s.conic

theorem variation : Variation s.t s.b E s.k s.x := by
  refine ⟨τ.hd,s.turn,s.spin,?_,?_,?_,?_,?_,s.vector,s.first⟩
  · have h := s.rateX
    unfold y at h
    linear_combination h
  · have h := s.rateA
    unfold y at h
    linear_combination h
  · have h := s.rateB
    unfold y at h
    linear_combination h
  · have h := s.rateS
    unfold y at h
    linear_combination h
  have h := s.rateZ
  unfold y at h
  linear_combination h

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
