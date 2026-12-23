module

public import QS.Proofs.TransverseAlgVariationRows
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! At a stationary point the five normal coordinates span just one mode, with z smaller. The
independent tangent direction of the conic has already been removed. -/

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

theorem stationary : s.b = 0 := by
  by_contra hn
  have n : E s.t ≠ 0 := by rw [s.turn]; exact mul_ne_zero hn s.ne
  have t : Transcendental (constants τ.hd) s.t :=
    τ.hd.transcendental_of_deriv_ne_zero (fun _ h => h) n
  exact s.variation.impossible (fun e => t (e.extendScalars (algebraMap ℝ _).injective)) s.conic

theorem angle : s.t^2 = 1 := by
  have h := s.conic
  rw [s.stationary] at h
  linear_combination h/2

theorem tn : s.t ≠ 0 := by
  intro e
  have p := s.angle
  rw [e] at p
  norm_num at p

theorem fixed :
    s.x 1 ≠ 0 ∧ s.x 0 = -4*s.x 1 ∧ s.x 4 = 0 ∧ s.y 1 = 0 := by
  have x := s.rateX
  have a₁ := s.rateA
  have b := s.rateB
  have r := s.rateS
  have z₁ := s.rateZ
  have t := s.turn
  have f := s.first
  simp only [s.stationary,s.angle,zero_mul,mul_zero,add_zero,zero_add,sub_zero,
    neg_zero,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (3:ℕ) ≠ 0)]
      at x a₁ b r z₁ t f
  unfold y at x a₁ b r z₁
  have h : 4*s.x 1-8*s.t*s.x 2-8*s.t*s.x 3-53*s.t*s.x 4 = 0 := by
    linear_combination f/8
  have j : s.x 0+4*s.x 1+8*s.t*s.x 2+4*s.t*s.x 3+24*s.t*s.x 4 = 0 := by
    have e := congrArg E h
    simp only [τ.hd.zero,τ.hd.mul,τ.hd.sub,τ.hd.ofNat,t] at e
    linear_combination (e+s.k*h-2*a₁+8*s.t*b+4*s.t*r+53*s.t*z₁)/2
  have m : s.x 0+4*s.x 1-4*s.t*s.x 4 = 0 := by
    have e := congrArg E j
    simp only [τ.hd.zero,τ.hd.mul,τ.hd.add,τ.hd.ofNat,t] at e
    linear_combination (e+s.k*j-x-2*a₁-8*s.t*b-2*s.t*r-24*s.t*z₁)/2
  have n : s.x 4 = 0 := by
    have e := congrArg E m
    simp only [τ.hd.zero,τ.hd.mul,τ.hd.add,τ.hd.sub,τ.hd.ofNat,t] at e
    apply mul_left_cancel₀ s.tn
    linear_combination (e+s.k*m-x-2*a₁+4*s.t*z₁-2*m)/24
  refine ⟨?_,by linear_combination m+4*s.t*n,n,?_⟩
  · intro p
    have zero : s.x 0 = 0 := by linear_combination m+4*s.t*n-4*p
    have u : s.x 2 = 0 := by
      apply mul_left_cancel₀ s.tn
      linear_combination j/4+h/8-zero/4-3*p/2+5*s.t*n/8
    have v₁ : s.x 3 = 0 := by
      apply mul_left_cancel₀ s.tn
      linear_combination -h/8+p/2-s.t*u-53*s.t*n/8
    apply s.vector
    funext i
    fin_cases i
    · exact zero
    · exact p
    · exact u
    · exact v₁
    exact n
  unfold y
  linear_combination (a₁+m+7*s.t*n)/2

end Direction

end Fast.Conic

end

end QS.RankTransverse.V
