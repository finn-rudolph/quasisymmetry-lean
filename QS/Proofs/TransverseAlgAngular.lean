module

public import QS.Proofs.TransverseAlgProjective
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The conic can be tested after the dimension bound. On the bounded part, the angular direction
is either variable or at one of two fixed points. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast

open QS.MixedArc QS.RankMixed.MixedArc

variable {z : Jet F} {J : F} {v : QS.MixedArc.Place F}

/-- Neither the isotropic nor the angular test is needed for the
dimension bound once p is known to be dominant. -/
theorem limits (h : Flow z) (hj : J^2 = -1)
    (list : ∀ v, Generic z J v → Listed z J v)
    (other : ∀ v, Generic z J v → ¬ Other z v) : AtInfinity z J := by
  intro o ho hu pole
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ z.base J :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  let v := constantsPlace h.euler (h.euler.deriv_eq_zero_of_sq_eq_neg_one hj)
    o ho (fun c hc => hu c (hi hc))
  have q : Generic z J v := ⟨hu,pole⟩
  have p := ((list v q).resolve_left (other v q)).1
  exact ⟨p.ne,p.inverse.bound,p.bound.1,p.bound.2.2.2.1⟩

/-- The Euler operator preserves the order filtration on the relative
algebraic closure. No such assertion is needed on the ambient field. -/
def Preserves (z : Jet F) (J : F) (v : QS.MixedArc.Place F) : Prop :=
  ∀ a ∈ closure (pairBase J z.K z.G), ∀ n, v.Bound a n → v.Bound (v.D a) n

theorem preserve (h : Flow z) (hk : z.D z.K ≠ 0) (hj : J^2 = -1)
    (hg : Transcendental (z.base J) z.G) (q : Generic z J v) (dv : v.D = z.euler)
    (p : Dominant z v) (c : (chart z z.p).conic v) : Preserves z J v := by
  have di := h.euler.deriv_eq_zero_of_sq_eq_neg_one hj
  have t : Transcendental (IntermediateField.adjoin ℝ ({J} : Set F)) z.K :=
    h.der.transcendental_of_deriv_ne_zero (fun _ e =>
      h.der.eq_zero_of_mem_adjoin (fun x hx => by
        rw [Set.mem_singleton_iff.mp hx,h.der.deriv_eq_zero_of_sq_eq_neg_one hj]) e) hk
  have pair : PairPlace v J z.K z.G := by
    refine ⟨by rw [dv,di],t,?_,?_,hg.ne_zero,q.pole⟩
    · rw [Tilt.base_eq]; exact hg
    rw [Tilt.base_eq]; exact q.unit
  have k : v.Bound (v.D z.K) 0 := by
    rw [dv,h.eulerK hk]
    have mk : z.K ∈ z.base J := IntermediateField.subset_adjoin ℝ _ (by simp)
    simpa only [add_zero] using (v.num 2).bound.mul (Evaluation.bounded v _ q.unit mk)
  have x : v.Exact (1-z.X/z.p) 0 := v.one.sub c.1
  have a : v.Small (z.D z.G/(2*z.G*z.p)) 0 := c.2.1
  let r := 2*(z.D z.G/(2*z.G*z.p))/(1-z.X/z.p)
  have hr : v.Bound r 0 := by
    simpa only [add_zero,sub_zero] using ((v.num 2).bound.mul a.bound).div x
  have d : v.D z.G = r*z.G := by
    have pn := p.ne
    have gn := hg.ne_zero
    rw [dv,Jet.euler]
    unfold r
    rw [show 1-z.X/z.p = (z.p-z.X)/z.p by rw [sub_div,div_self pn]]
    have kn : z.p-z.X ≠ 0 := fun f => hk (by rw [h.dK,f,mul_zero])
    field_simp
  intro b mb n bn
  simpa only [add_zero] using pair.rate (in_closure.mp mb) d k hr bn

end Fast

end

end QS.RankTransverse.V
