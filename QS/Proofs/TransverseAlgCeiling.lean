module

public import QS.Proofs.TransverseAlgPoint
public import QS.Proofs.TransverseAlgRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Only degree three in the regrouped C can survive after division by K p X². The conic controls
the two speed terms. -/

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

namespace Thin

variable (s : Thin v z J H m)
include s

theorem md : Tilt.d z ∈ unitBase J z.K := (units s.pair s.norm).2

theorem dot : v.Bound (Joint.radial z) (-1) := by
  have e := s.fixed
  have f := s.state
  simp only [offset,Jet.G,f.der.add,f.der.div_ofNat,f.dK,f.der.sq] at e
  have q : Joint.radial z = -z.K*(z.p-z.X)/4 := by unfold Joint.radial; linear_combination e/2
  rw [q]
  have p := s.pole.bound.mono (by linarith [s.le] : -1 ≤ -m)
  exact ((s.k.neg.bound.mul (p.sub s.pair.pole.bound)).div (v.num 4)).mono (by linarith)

theorem area_mem : area z ∈ field z J := by
  have t := memT s.norm s.free
  exact sub_mem (mul_mem s.free (s.memD t)) (mul_mem t (s.memD s.free))

theorem area_bound : v.Bound (area z) (-1) := by
  have dt := s.d_bound (memT s.norm s.free) s.temp
  have a := s.g.bound.mul dt
  have q := (a.sub ((s.dot.mul s.temp).mono (by linarith))).div s.pole
  rw [show (z.G*z.D z.T-Joint.radial z*z.T)/z.p = area z from (div_eq_iff s.pole.ne).mpr
    (by unfold Jet.G Joint.radial area; ring)] at q
  exact q.mono (by linarith)

theorem speed_bound : v.Bound (speed z) (-2) := by
  have a := ((s.dot.pow 2).add (s.area_bound.pow 2)).div s.g
  rw [show (Joint.radial z^2+area z^2)/z.G = speed z from (div_eq_iff s.g.ne).mpr
    (by unfold Jet.G Joint.radial area speed; ring)] at a
  exact a.mono (by norm_num)

theorem size : Size v 1 z := by
  have p := s.free
  have t := memT s.norm s.free
  have q : Joint.radial z ∈ field z J := add_mem (mul_mem p (s.memD p)) (mul_mem t (s.memD t))
  have l := s.le
  refine ⟨le_rfl,s.pair.pole.bound,s.k.bound,s.r.bound,
    s.pole.bound.mono (by linarith),s.temp.mono (by linarith),
    (s.d_bound p s.pole.bound).mono (by linarith),(s.d_bound t s.temp).mono (by linarith),
    s.g.bound,s.dot,s.area_bound,?_,?_,?_⟩
  · exact (s.d_bound q s.dot).mono (by norm_num)
  · exact (s.d_bound s.area_mem s.area_bound).mono (by norm_num)
  · exact s.speed_bound.mono (by norm_num)

theorem ceiling : v.Small ((leading z+middleC z)/(z.K*z.p*z.X^2)) 0 :=
  ((s.size.middle s.state).div ((s.k.mul s.pole).mul
    (s.pair.pole.pow 2))).small (by push_cast; linarith [s.pos])

theorem lower :
    v.Bound (area z - (A z*z.X^2+B z H*z.X)) (-m) := by
  rw [Joint.split s.state s.fixed s.norm]
  have b : v.Bound ((algebraMap ℝ F z.c.I)^2-3*z.G-Tilt.d z*z.K) 0 := by
    apply s.base
    exact sub_mem (sub_mem (pow_mem ((unitBase J z.K).algebraMap_mem _) _)
      (mul_mem (ofNat_mem _ 3) (memG s.norm))) (mul_mem s.md memK)
  have f := (b.mul s.temp).sub ((v.real z.c.j).mul s.pole.bound)
  rw [add_assoc,add_sub_cancel_left]
  exact (f.mono (by linarith)).add
    ((s.base (Joint.mem_rem s.state.toFlow s.norm)).mono (by linarith [s.pos]))

theorem head : v.Bound (A z*z.X^2+B z H*z.X) (-1) := by
  have q := s.area_bound.sub (s.lower.mono (by linarith [s.le]))
  rwa [sub_sub_cancel] at q

end Thin

end Equal

end

end QS.RankTransverse.V
