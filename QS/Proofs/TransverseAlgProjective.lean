module

public import QS.Proofs.TransverseAlgAxis
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Input to the projective calculations. Keep equations on leading forms as strict valuation
inequalities. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast

open QS.MixedArc

structure Chart (F : Type*) where
  x : F
  u : F
  t : F
  a : F
  b : F
  s : F

def chart (z : Jet F) (W : F) : Chart F :=
  let β := (z.p*z.D z.T-z.T*z.D z.p)/z.G
  ⟨z.X/W,z.p/W,z.T/W,z.D z.G/(2*z.G*W),β/W,z.D β/W^2⟩

namespace Chart

variable (d : Chart F) (v : QS.MixedArc.Place F)

def bounded : Prop :=
  v.Bound d.x 0 ∧ v.Bound d.u 0 ∧ v.Bound d.t 0 ∧ v.Bound d.a 0 ∧
    v.Bound d.b 0 ∧ v.Bound d.s 0

def conic : Prop :=
  v.Small d.x 0 ∧ v.Small d.a 0 ∧ v.Small (d.s+2*d.u*d.b) 0 ∧
    v.Small ((d.b+2*d.t)^2-2*(d.u^2+d.t^2)) 0

/-- Isotropic family in the chart u=1. The last equation has been
multiplied by two to clear the denominator in the principal D₀a. -/
def iso (j : F) : Prop :=
  v.Small (d.t+j) 0 ∧ v.Small (d.b-j*(d.a+2)) 0 ∧
    v.Small (4*d.a+d.a*d.x+d.x) 0 ∧
    v.Small (2*d.s-j*(d.x*(1+d.a)+4*d.a-4*d.a^2-8)) 0

/-- Possible directions when p is smaller than the largest coordinate.
The four alternatives are the angular conic, vertical family, pure
tilt and the isolated direction with only t nonzero. -/
def exceptional : Prop :=
  v.Small d.u 0 ∧ (d.conic v ∨
    (v.Small d.x 0 ∧ v.Small d.t 0 ∧ v.Small (d.s^2+4*d.a^4) 0) ∨
    (v.Small d.t 0 ∧ v.Small d.a 0 ∧ v.Small d.b 0 ∧ v.Small d.s 0) ∨
    (v.Small d.x 0 ∧ v.Small d.a 0 ∧ v.Small d.b 0 ∧ v.Small d.s 0))

end Chart

/-- An order over generic curvature, used only for values of polynomials.
The local differential rule on the constants is sufficient. -/
structure Generic (z : Jet F) (J : F) (v : QS.MixedArc.Place F) : Prop where
  unit : ∀ x ∈ z.base J, x ≠ 0 → v.ord x = 0
  pole : v.ord z.G = -1

def Other (z : Jet F) (v : QS.MixedArc.Place F) : Prop :=
  let β := (z.p*z.D z.T-z.T*z.D z.p)/z.G
  ∃ W ∈ ({z.X,z.T,z.D z.G/(2*z.G),β} : Set F), W ≠ 0 ∧ v.ord W < 0 ∧
    (chart z W).bounded v ∧ (chart z W).exceptional v

structure Dominant (z : Jet F) (v : QS.MixedArc.Place F) : Prop where
  ne : z.p ≠ 0
  pole : v.ord z.p < 0
  bound : (chart z z.p).bounded v

def Listed (z : Jet F) (J : F) (v : QS.MixedArc.Place F) : Prop :=
  Other z v ∨ (Dominant z v ∧ ((chart z z.p).conic v ∨
    ∃ j, (j = J ∨ j = -J) ∧ (chart z z.p).iso v j))

variable {z : Jet F} {J j : F} {v : QS.MixedArc.Place F}

theorem small_factor {a b : F} (ma : v.Bound a 0) (mb : v.Bound b 0)
    (h : v.Small (a*b) 0) : v.Small a 0 ∨ v.Small b 0 := by
  rcases ma.cases with e|e
  · exact .inl e
  rcases mb.cases with f|f
  · exact .inr f
  exact ((e.mul f).absurd (by simpa using h)).elim

namespace Dominant

variable (p : Dominant z v)
include p

theorem inverse : v.Small z.p⁻¹ 0 := .inr (by rw [v.ho.inv p.ne]; exact neg_pos.mpr p.pole)

theorem angle (q : Generic z J v) (hj : J^2 = -1)
    (h : (chart z z.p).conic v) (e : v.Small (1+(z.T/z.p)^2) 0) :
    Direction z J v.ord := by
  let d := chart z z.p
  have mj : v.Bound J 0 := Evaluation.bounded v _ q.unit
    (IntermediateField.subset_adjoin ℝ _ (by simp))
  have mt : v.Bound d.t 0 := p.bound.2.2.1
  have f : v.Small ((d.t+J)*(d.t-J)) 0 := by
    rw [show (d.t+J)*(d.t-J) = 1+d.t^2 by linear_combination -hj]
    exact e
  have t : ∃ j, (j = J ∨ j = -J) ∧ v.Small (d.t+j) 0 := by
    rcases small_factor (mt.add mj) (mt.sub mj) f with r|r
    · exact ⟨J,.inl rfl,r⟩
    exact ⟨-J,.inr rfl,by simpa only [sub_eq_add_neg] using r⟩
  obtain ⟨j,sj,tj⟩ := t
  have u : d.u = 1 := div_self p.ne
  have g : v.Small ((d.b+2*d.t)^2-2*(d.u^2+d.t^2)) 0 := h.2.2.2
  have l : v.Small (d.s+2*d.u*d.b) 0 := h.2.2.1
  rw [u,one_pow] at g
  rw [u,mul_one] at l
  change v.Small (1+d.t^2) 0 at e
  have g' := g.add (show v.Small (2*(1+d.t^2)) 0 by
    simpa only [add_zero] using (v.num 2).bound.mulS e)
  rw [sub_add_cancel,pow_two] at g'
  have m : v.Bound (d.b+2*d.t) 0 := p.bound.2.2.2.2.1.add
    (by simpa only [add_zero] using (v.num 2).bound.mul mt)
  have b : v.Small (d.b-2*j) 0 := by
    rw [show d.b-2*j=d.b+2*d.t-2*(d.t+j) by ring]
    exact ((small_factor m m g').elim id id).sub
      (by simpa only [add_zero] using (v.num 2).bound.mulS tj)
  have s : v.Small (d.s+4*j) 0 := by
    rw [show d.s+4*j=d.s+2*d.b-2*(d.b-2*j) by ring]
    exact l.sub (by simpa only [add_zero] using (v.num 2).bound.mulS b)
  exact ⟨p.ne,p.inverse,h.1,h.2.1,j,sj,tj,b,s⟩

theorem isotropic (q : Generic z J v) (sj : j = J ∨ j = -J)
    (h : (chart z z.p).iso v j) (x : v.Small (z.X/z.p) 0) :
    Direction z J v.ord := by
  let d := chart z z.p
  have mx : v.Small d.x 0 := x
  have a₀ : v.Bound d.a 0 := p.bound.2.2.2.1
  have mj : v.Bound j 0 := by
    have m := Evaluation.bounded v _ q.unit (x := J) (IntermediateField.subset_adjoin ℝ _ (by simp))
    rcases sj with rfl|rfl
    · exact m
    exact m.neg
  have a : v.Small d.a 0 := by
    have s : v.Small (4*d.a+d.a*d.x+d.x) 0 := h.2.2.1
    have r := (s.sub mx).sub (show v.Small (d.a*d.x) 0 by simpa using a₀.mulS mx)
    rw [add_sub_cancel_right,add_sub_cancel_right] at r
    simpa using r.cancel (v.num 4)
  have b : v.Small (d.b-2*j) 0 := by
    rw [show d.b-2*j=d.b-j*(d.a+2)+j*d.a by ring]
    exact h.2.1.add (by simpa using mj.mulS a)
  have s : v.Small (d.s+4*j) 0 := by
    have r : v.Small (d.x*(1+d.a)+4*d.a-4*d.a^2) 0 := by
      rw [show 4*d.a^2=4*d.a*d.a by ring]
      have l : v.Small (4*d.a) 0 := by simpa using (v.num 4).bound.mulS a
      exact ((show v.Small (d.x*(1+d.a)) 0 by simpa using mx.mul (v.one.bound.add a₀)).add l).sub
        (by simpa using l.mul a₀)
    have m : v.Small (2*(d.s+4*j)) 0 := by
      rw [show 2*(d.s+4*j)=2*d.s-j*(d.x*(1+d.a)+4*d.a-4*d.a^2-8)
          +j*(d.x*(1+d.a)+4*d.a-4*d.a^2) by ring]
      exact h.2.2.2.add (by simpa using mj.mulS r)
    simpa using m.cancel (v.num 2)
  exact ⟨p.ne,p.inverse,x,a,j,sj,h.1,b,s⟩

end Dominant

/-- Classification and the three exclusions are local in a single
order over the generic curvature. No ambient power rule is used. -/
theorem principal (h : Flow z) (hj : J^2 = -1)
    (list : ∀ v, Generic z J v → Listed z J v)
    (other : ∀ v, Generic z J v → ¬ Other z v)
    (conic : ∀ v, Generic z J v → v.D = z.euler → Dominant z v → (chart z z.p).conic v →
      v.Small (1+(z.T/z.p)^2) 0)
    (iso : ∀ v, Generic z J v → v.D = z.euler → Dominant z v → ∀ j, (j = J ∨ j = -J) →
      (chart z z.p).iso v j → v.Small (z.X/z.p) 0) :
    Principal z J := by
  intro o ho hu pole
  have hi : IntermediateField.adjoin ℝ ({J} : Set F) ≤ z.base J :=
    IntermediateField.adjoin.mono _ _ _ (by simp)
  let v := constantsPlace h.euler (h.euler.deriv_eq_zero_of_sq_eq_neg_one hj)
    o ho (fun c hc => hu c (hi hc))
  have q : Generic z J v := ⟨hu,pole⟩
  obtain ⟨p,a⟩ := (list v q).resolve_left (other v q)
  rcases a with a|⟨j,s,b⟩
  · exact p.angle q hj a (conic v q rfl p a)
  exact p.isotropic q s b (iso v q rfl p j s b)

end Fast

end

end QS.RankTransverse.V
