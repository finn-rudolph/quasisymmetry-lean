module

public import QS.Proofs.TransverseAlgSpecial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Choose the conic sign and restrict the Riccati equation. The normalized derivative of the rate
is read via u=(p-X)/W. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


namespace BasePole

variable (a : BasePole v z J W m)
include a

variable {ψ : regular a.germ →ₐ[ℝ] R} {E : R → R}
variable (σ : Reduction ψ E)
include σ

theorem angle : (σ.val (z.T/z.p))^2 = -1 := by
  have e := (a.pit σ).sq.add (Image.one σ)
  have q := e.eq ((a.piG σ).mul (Image.small σ a.fp).sq)
    (by rw [Jet.G]; field_simp [a.pole.ne]; ring)
  linear_combination q

theorem sign : ∃ j : F, j^2 = -1 ∧ Image σ j (σ.val (z.T/z.p)) := by
  have f := (a.piJ_sq σ).trans (a.angle σ).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp f with e|e
  · exact ⟨J,a.hj,(a.piJ σ).replace rfl e⟩
  exact ⟨-J,by rw [neg_sq,a.hj],(a.piJ σ).neg.replace rfl (neg_eq_iff_eq_neg.mpr e)⟩

theorem angle_mem : σ.val (z.T/z.p) ∈ IntermediateField.adjoin ℝ ({σ.val J} : Set R) := by
  have h : σ.val J ∈ IntermediateField.adjoin ℝ ({σ.val J} : Set R) :=
    IntermediateField.subset_adjoin ℝ _ (by simp)
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((a.angle σ).trans (a.piJ_sq σ).symm) with e|e
  · rw [e]; exact h
  rw [e]; exact neg_mem h

theorem scale_D {c : F} (mc : c ∈ curve J z.K) :
    E (σ.val c) = (σ.val (z.p/W)-σ.val (z.X/W))*σ.val (z.euler c) := by
  have n : z.p-z.X ≠ 0 := fun e => a.moving (by rw [a.state.dK,e,mul_zero])
  have f := Tilt.closed a.state.toFlow a.moving a.hj _ mc
  apply (Image.value σ (a.uc.reg mc)).deriv.eq
    (((a.piy σ).sub (a.pix σ)).mul (Image.value σ (a.uc.reg f)))
  rw [a.deriv,Jet.euler,← sub_div]
  field_simp [a.big.ne]

theorem dk_face : E (σ.val z.K) =
    2*(σ.val (z.p/W)-σ.val (z.X/W))*σ.val z.K := by
  have k := a.scale_D σ inK
  have m := ((Image.num σ 2).mul (a.piK σ)).val
  rw [a.state.eulerK a.moving,m] at k
  rw [k]
  ring

theorem logG : Image σ (z.D z.G/z.G/W) (E (σ.val z.G)/σ.val z.G) := by
  have t := ((a.piG σ).deriv.div (a.piG σ) a.g)
  exact t.replace (by rw [a.deriv,div_right_comm]) rfl

theorem riccati : Image σ (z.D z.X/W/W) (σ.val (z.X/W)^2) := by
  have mx : z.D z.X ∈ ambient z J := by
    have t := mul_mem (a.closed _ a.mx) a.mw
    rwa [a.cd,ratio,div_mul_cancel₀ _ a.big.ne] at t
  have m := sub_mem mx (mul_mem (mul_mem a.mw a.mw) (pow_mem (div_mem a.mx a.mw) 2))
  have t : a.germ.Van ((z.D z.X-W*W*(z.X/W)^2)/W/W) :=
    ⟨div_mem (div_mem m a.mw) a.mw,((a.dx.div a.big).div a.big).small (by norm_num)⟩
  refine ((Image.small σ t).add (a.pix σ).sq).replace ?_ (by ring)
  field_simp [a.big.ne]
  ring

theorem dx_face : E (σ.val (z.X/W)) =
    σ.val (z.X/W)*(σ.val (z.X/W)-σ.val (z.D W/W/W)) := by
  have t := (a.pix σ).deriv.eq ((a.riccati σ).sub ((a.pix σ).mul (a.pil σ))) (by
    rw [a.deriv,a.state.der.div a.big.ne]
    field_simp [a.big.ne])
  linear_combination t

theorem choices :
    (σ.val (z.p/W)=1 ∧ σ.val (z.D W/W/W)=σ.val (z.D z.p/z.p/W)) ∨
    (σ.val (z.X/W)=1 ∧ σ.val (z.p/W)=0 ∧ σ.val (z.D W/W/W)=1) := by
  rcases a.chart with ⟨e,_⟩|⟨e,l,_⟩
  · exact .inl ⟨(a.piy σ).eq (Image.one σ) (by rw [← e,div_self a.big.ne]),
      (a.pil σ).eq (a.piw σ) (by rw [e])⟩
  have f := (a.pix σ).eq (Image.one σ) (by rw [← e,div_self a.big.ne])
  refine .inr ⟨f,(a.piy σ).vanish ((a.pole.bound.div a.big).small (by linarith)),?_⟩
  rw [(a.pil σ).eq (a.riccati σ) (by rw [e]),f,one_pow]

theorem initial :
    Laws (σ.val z.G) (σ.val z.K*(2-algebraMap ℝ R z.c.e)) (σ.val z.K*σ.val (z.p/W))
      (((algebraMap ℝ R z.c.I)^2+σ.val (z.T/z.p)*algebraMap ℝ R z.c.j)*σ.val (z.p/W))
      (σ.val (z.X/W)) (σ.val (z.p/W))
      (seq E (σ.val (z.D W/W/W)) (σ.val (z.D z.p/z.p/W)) 1)
      (seq E (σ.val (z.D W/W/W)) (E (σ.val z.G)/σ.val z.G-σ.val (z.D z.p/z.p/W)) (1/2)) := by
  obtain ⟨j,t,u⟩ := a.sign σ
  exact Source.laws ⟨a.state,a.big.ne,a.pole.ne,t,a.deriv,u,a.piK σ,a.pir σ,a.piG σ,a.pix σ,
    a.piy σ,a.pit σ,Image.small σ a.fp,a.piw σ,a.pil σ,a.logG σ⟩ a.fw

end BasePole

end Boundary

end

end QS.RankTransverse.V
