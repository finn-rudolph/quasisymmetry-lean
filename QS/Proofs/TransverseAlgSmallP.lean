module

public import QS.Proofs.TransverseAlgLocation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Stationary directions with p smaller than the scale give the isolated point, pure tilt, or the
vertical family. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Projective

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {R : Type} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {z : Jet F} {J : F}

variable {E : R → R} {ψ : regular (passive v) →ₐ[ℝ] R} {σ : Reduction ψ E}

variable {W : F} {x u t a b s m : R}

namespace Equilibrium

theorem fixedX (h : Equilibrium x u t a b s m) : x = 0 ∨ x = m := by
  have z : x*(x-m)=0 := by linear_combination h.X
  exact (mul_eq_zero.mp z).imp_right sub_eq_zero.mp

theorem isolated (h : Equilibrium x 0 t a b s m) (n : t ≠ 0) :
    x = 0 ∧ a = 0 ∧ b = 0 ∧ s = 0 := by
  have r : b = 0 := by
    apply mul_left_cancel₀ n
    linear_combination -h.P
  have k : m = a := by
    apply mul_left_cancel₀ n
    linear_combination -h.T
  subst m
  have e : a = 0 := by
    apply (pow_eq_zero_iff (by decide : (2:ℕ) ≠ 0)).mp
    rcases h.fixedX with f|f
    · linear_combination (-h.A+a*f)/6
    linear_combination (-h.A+a*f)/5
  exact ⟨h.fixedX.elim id (·.trans e),e,r,by rw [h.B,r,mul_zero]⟩

theorem tilt (h : Equilibrium x 0 0 a b s m) (n : x ≠ 0) :
    a = 0 ∧ b = 0 ∧ s = 0 := by
  have k := h.fixedX.resolve_left n
  subst m
  have f : a * (x+4*a) = 0 := by linear_combination -h.A
  have g := h.S
  rw [rate,h.B] at g
  have r : b = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 n)
    rcases mul_eq_zero.mp f with e|e
    · rw [e] at g
      linear_combination -g/14
    linear_combination (-g-5*x*b*e)/9
  refine ⟨?_,r,by rw [h.B,r,mul_zero]⟩
  rcases mul_eq_zero.mp f with e|e
  · exact e
  have p : a = -x/4 := by linear_combination e/4
  have q := h.Q
  rw [quartic,h.B,p,r] at q
  apply False.elim
  apply pow_ne_zero 4 n
  linear_combination 8*q/105

theorem smaller (h : Equilibrium x 0 t a b s m) (p : Point σ z W x 0 t a b s) :
    (chart z W).exceptional v := by
  refine ⟨vanish p.pu rfl,Or.inr ?_⟩
  by_cases n : t = 0
  · subst t
    by_cases f : x = 0
    · subst x
      have q := h.Q
      unfold quartic at q
      have e : s^2+4*a^4 = 0 := by linear_combination q/8
      have t : Image σ ((chart z W).a^4) (a^4) := by
        simpa only [← pow_mul] using p.pa.sq.sq
      exact .inl ⟨vanish p.px rfl,vanish p.pt rfl,
        vanish (p.ps.sq.add ((Image.num σ 4).mul t)) e⟩
    obtain ⟨e,r,g⟩ := h.tilt f
    exact .inr (.inl ⟨vanish p.pt rfl,vanish p.pa e,vanish p.pb r,vanish p.ps g⟩)
  obtain ⟨f,e,r,g⟩ := h.isolated n
  exact .inr (.inr ⟨vanish p.px f,vanish p.pa e,vanish p.pb r,vanish p.ps g⟩)

end Equilibrium

end Fast.Projective

end

end QS.RankTransverse.V
