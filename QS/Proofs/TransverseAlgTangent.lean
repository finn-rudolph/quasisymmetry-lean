module

public import QS.Proofs.TransverseAlgBlowup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The induced derivation moves t and b along the angular conic. A nonstationary point has
transcendental t. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

universe u
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast.Conic.Data

open QS.MixedArc QS.RankMixed.MixedArc Equal Specialize

variable {z : Jet F} {J : F} {v : QS.MixedArc.Place F}
variable (a : Data z J v)
include a

theorem turn_eq : (1-(chart z z.p).x)*v.D (chart z z.p).t = (chart z z.p).b*(1+(chart z z.p).t^2) := by
  have pn := a.p.ne
  have gn := a.state.spin
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  change (1-z.X/z.p)*v.D (z.T/z.p) =
    ((z.p*z.D z.T-z.T*z.D z.p)/z.G/z.p)*(1+(z.T/z.p)^2)
  rw [a.dv,Jet.euler,a.state.der.div pn]
  field_simp
  simp only [Jet.G]

theorem radial : z.D z.p/z.p^2 = (chart z z.p).a-(chart z z.p).t*(chart z z.p).b := by
  have pn := a.p.ne
  have gn := a.state.spin
  change z.D z.p/z.p^2 = z.D z.G/(2*z.G*z.p) -
    z.T/z.p*((z.p*z.D z.T-z.T*z.D z.p)/z.G/z.p)
  field_simp
  simp only [Jet.G,a.state.der.add,pow_two,a.state.der.mul]
  ring

theorem spin_eq : (1-(chart z z.p).x)*v.D (chart z z.p).b = (chart z z.p).s-((chart z z.p).a-(chart z z.p).t*(chart z z.p).b)*(chart z z.p).b := by
  have pn := a.p.ne
  have kn : z.p-z.X ≠ 0 := fun f => a.moving (by rw [a.state.dK,f,mul_zero])
  let B := (z.p*z.D z.T-z.T*z.D z.p)/z.G
  rw [← a.radial]
  change (1-z.X/z.p)*v.D (B/z.p) = z.D B/z.p^2-(z.D z.p/z.p^2)*(B/z.p)
  rw [a.dv,Jet.euler,a.state.der.div pn]
  field_simp

variable {ψ : regular a.germ →ₐ[ℝ] R} {E : R → R}
variable (σ : Reduction ψ E)
include σ

theorem t : Image σ (chart z z.p).t (σ.val (chart z z.p).t) :=
  Image.value σ ⟨div_mem base.2.1 base.1,a.p.bound.2.2.1⟩

theorem b : Image σ (chart z z.p).b (σ.val (chart z z.p).b) :=
  Image.value σ ⟨div_mem a.mb base.1,a.p.bound.2.2.2.2.1⟩

theorem x : Image σ (chart z z.p).x 0 := Image.small σ ⟨div_mem base.2.2.1 base.1,a.c.1⟩

theorem conic : (σ.val (chart z z.p).b+2*σ.val (chart z z.p).t)^2 = 2*(1+(σ.val (chart z z.p).t)^2) := by
  have r := a.c.2.2.2
  rw [show (chart z z.p).u = 1 from div_self a.p.ne,one_pow] at r
  exact sub_eq_zero.mp ((((a.b σ).add ((Image.num σ 2).mul (a.t σ))).sq.sub
    ((Image.num σ 2).mul ((Image.one σ).add (a.t σ).sq))).vanish r)

theorem turn : E (σ.val (chart z z.p).t) = σ.val (chart z z.p).b*(1+(σ.val (chart z z.p).t)^2) := by
  have h := (((Image.one σ).sub (a.x σ)).mul (a.t σ).deriv).eq
    ((a.b σ).mul ((Image.one σ).add (a.t σ).sq)) a.turn_eq
  simpa using h

theorem spin : E (σ.val (chart z z.p).b) = σ.val (chart z z.p).b*(σ.val (chart z z.p).b*σ.val (chart z z.p).t-2) := by
  have m : Image σ (chart z z.p).a 0 := Image.small σ ⟨div_mem (a.closed.mem _ a.mg)
    (mul_mem (mul_mem (ofNat_mem _ 2) a.mg) base.1),a.c.2.1⟩
  have n : Image σ (chart z z.p).s (σ.val (chart z z.p).s) :=
    Image.value σ ⟨div_mem (a.closed.mem _ a.mb) (pow_mem base.1 2),a.p.bound.2.2.2.2.2⟩
  have r := a.c.2.2.1
  rw [show (chart z z.p).u = 1 from div_self a.p.ne,mul_one] at r
  have e := (n.add ((Image.num σ 2).mul (a.b σ))).vanish r
  have h := (((Image.one σ).sub (a.x σ)).mul (a.b σ).deriv).eq
    (n.sub ((m.sub ((a.t σ).mul (a.b σ))).mul (a.b σ))) a.spin_eq
  linear_combination h + e

end Fast.Conic.Data

end

end QS.RankTransverse.V
