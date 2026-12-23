module

public import QS.Proofs.TransverseAlgEqualQ
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The rotation at a pole with bounded p/X and its two derivatives. For d=3 compute it directly
in Q before taking residues. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section



namespace Equal

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {z : Jet F} {v : QS.MixedArc.Place F} {J : F} {H : ℝ} {m : ℚ}
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {h : Thin v z J H m} {E : R → R} {ψ : regular h.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

open Joint

def rate (E : R → R) (y w l : R) := E l + (2*y-2+w)*l
def accel (E : R → R) (y w l : R) := E (rate E y w l) + (2*y-1+w)*rate E y w l

namespace Point

variable (s : Point h σ)
include s

theorem special (e : s.d = 3) :
    Image σ (area z/(z.K*z.p)) (s.t*(-2*s.r-9/4)) := by
  obtain ⟨i,b⟩ := s.real3 e
  have t := Joint.mem_rem (J := J) h.state.toFlow h.norm
  have v₀ : h.germ.Van (Joint.rem z/(z.K*z.p)) :=
    ⟨div_mem (Tilt.sub t) (mul_mem (Tilt.sub memK) h.free),
      ((h.base t).div (h.k.mul h.pole)).small (by linarith [h.pos])⟩
  refine (((s.pr.sub ((Image.num σ 3).mul s.pg)).sub
    (Image.num σ 3)).mul s.pt |>.add (Image.small σ v₀)).replace ?_ (by ring)
  rw [Joint.split h.state h.fixed h.norm,A,B,line,s.d3 e,b,map_zero,← map_pow,i]
  field_simp [h.k.ne,h.pole.ne]
  ring

theorem size (nd : s.d ≠ 3) : m = 1 := by
  apply le_antisymm h.le
  by_contra! l
  have y := s.py.vanish ((h.pole.bound.div h.pair.pole).small (by linarith))
  have q := s.q
  rw [y,mul_zero,add_zero] at q
  exact nd (sub_eq_zero.mp q)

theorem rotation : ∃ l, Image σ (area z/(z.K*z.p)) (s.t*l) ∧
    (s.d = 3 → s.b = s.r ∧ l = -2*s.r-9/4) := by
  by_cases e : s.d = 3
  · exact ⟨_,s.special e,fun _ => ⟨s.b3 e,rfl⟩⟩
  have q := Image.value σ (x := area z/(z.K*z.p))
    ⟨div_mem h.area_mem (mul_mem (Tilt.sub memK) h.free),
      (h.area_bound.div (h.k.mul h.pole)).mono (by linarith [s.size e])⟩
  refine ⟨-s.t*σ.val (area z/(z.K*z.p)),q.replace rfl ?_,fun d => (e d).elim⟩
  rw [← mul_assoc,mul_neg,← sq,s.tt]
  ring

variable {l : R} (p : Image σ (area z/(z.K*z.p)) (s.t*l))
include p

theorem polar : (s.r-1/4)*s.w = (1-s.y)/4+s.y*l := by
  have q := (s.pg.mul s.pw).eq (s.radial.sub ((s.py.mul s.pt).mul p)) (by
    unfold Jet.G Joint.radial area
    field_simp [h.k.ne,h.pair.pole.ne,h.pole.ne]
    ring)
  linear_combination q-s.y*l*s.tt

theorem turn : Image σ (z.D (area z)/(z.K*z.p*z.X)) (s.t*rate E s.y s.w l) := by
  refine (jet (mul_ne_zero h.k.ne h.pole.ne) p
    (log_product h.k.ne h.pole.ne s.logK s.pw)).replace rfl ?_
  rw [σ.hd.mul,σ.hd.deriv_eq_zero_of_sq_eq_neg_one s.tt,rate]
  ring

theorem turnD : Image σ (z.D (z.D (area z))/(z.K*z.p*z.X*z.X))
    (s.t*accel E s.y s.w l) := by
  refine (jet (mul_ne_zero (mul_ne_zero h.k.ne h.pole.ne) h.pair.pole.ne) (s.turn p)
    (log_product (mul_ne_zero h.k.ne h.pole.ne) h.pair.pole.ne
      (log_product h.k.ne h.pole.ne s.logK s.pw) s.logX)).replace rfl ?_
  rw [σ.hd.mul,σ.hd.deriv_eq_zero_of_sq_eq_neg_one s.tt,accel]
  ring

end Point
end Equal

end

end QS.RankTransverse.V
