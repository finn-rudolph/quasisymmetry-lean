module

public import QS.Data.TransverseAlgQuartic
public import QS.Proofs.TransverseAlgStill
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Translate stationary directions into valuation conditions in the two charts of the principal
list. -/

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

/-- Coordinates of the initial point in a chart with scale W. -/
structure Point (σ : Reduction ψ E) (z : Jet F) (W : F) (x u t a b s : R) : Prop where
  px : Image σ (chart z W).x x
  pu : Image σ (chart z W).u u
  pt : Image σ (chart z W).t t
  pa : Image σ (chart z W).a a
  pb : Image σ (chart z W).b b
  ps : Image σ (chart z W).s s

variable {W : F} {x u t a b s m : R}

namespace Point

variable (p : Point σ z W x u t a b s)
include p

theorem bounded : (chart z W).bounded v :=
  ⟨p.px.reg.bd,p.pu.reg.bd,p.pt.reg.bd,p.pa.reg.bd,p.pb.reg.bd,p.ps.reg.bd⟩

theorem angle (hx : x = 0) (ha : a = 0) (hs : s+2*u*b = 0)
    (ht : (b+2*t)^2 = 2*(u^2+t^2)) : (chart z W).conic v := by
  refine ⟨vanish p.px hx,vanish p.pa ha,vanish
    (p.ps.add (((Image.num σ 2).mul p.pu).mul p.pb)) hs,?_⟩
  exact vanish (((p.pb.add ((Image.num σ 2).mul p.pt)).sq).sub
    ((Image.num σ 2).mul (p.pu.sq.add p.pt.sq))) (sub_eq_zero.mpr ht)

theorem isotropic {j : R} (pj : Image σ J j) (e : t = -j) (f : b = j*(a+2))
    (g : 4*a+a*x+x = 0) (h : 2*s=j*(x*(1+a)+4*a-4*a^2-8)) :
    (chart z W).iso v J := by
  refine ⟨vanish (p.pt.add pj) (by rw [e,neg_add_cancel]),
    vanish (p.pb.sub (pj.mul (p.pa.add (Image.num σ 2)))) (sub_eq_zero.mpr f),
    vanish ((((Image.num σ 4).mul p.pa).add (p.pa.mul p.px)).add p.px) g,?_⟩
  have l := (p.px.mul ((Image.one σ).add p.pa)).add ((Image.num σ 4).mul p.pa)
  exact vanish (((Image.num σ 2).mul p.ps).sub
    (pj.mul ((l.sub ((Image.num σ 4).mul p.pa.sq)).sub (Image.num σ 8)))) (sub_eq_zero.mpr h)

end Point

/-- Only the stationary tests need the initial jets. For a smaller p
there is no additional jet assumption. -/
def Stationary (z : Jet F) (v : QS.MixedArc.Place F) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : CharZero R) (_ : Algebra ℝ R) (E : R → R)
    (ψ : regular (passive v) →ₐ[ℝ] R) (σ : Reduction ψ E) (x t a b s m : R),
    (z.p ≠ 0 ∧ v.ord z.p < 0 ∧ Point σ z z.p x 1 t a b s ∧
      Equilibrium x 1 t a b s m ∧ ∃ K r, Fixed σ z x t m K r) ∨
    (∃ W ∈ ({z.X,z.T,z.D z.G/(2*z.G),(z.p*z.D z.T-z.T*z.D z.p)/z.G} : Set F),
      W ≠ 0 ∧ v.ord W < 0 ∧ Point σ z W x 0 t a b s ∧ Equilibrium x 0 t a b s m)

end Fast.Projective

end

end QS.RankTransverse.V
