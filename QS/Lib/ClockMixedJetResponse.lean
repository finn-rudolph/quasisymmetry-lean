module

public import QS.Lib.ClockMixedJetSymbol
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Application of the symbol to two jets agreeing below m
and with x already fixed at m. The two derivatives of y use
flow + P throughout. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

open ActiveClock Slice Packed

def diff (m : ℕ) (u v : Polynomial ℂ) := u.coeff m - v.coeff m

/-- Linear response to changes in P and y. -/
def qp (g m : ℂ) := 2*g*(4*g+1)*(m-3)
def qy (g m : ℂ) := -4*g^2*(m-3)*(2*m-3)
def cp (g m : ℂ) := 6*g^2*(16*g*m-74*g+7*m-23)
def cy (g m : ℂ) := -6*g^2*(16*g*m^2-98*g*m+108*g-m^2+m)

structure Moving (e : Input) (m : ℕ) (r t : State) : Prop extends Match m r t where
  st : Start e r
  pos : 0 < m
  fixed : r.x.coeff m = t.x.coeff m

namespace Moving

variable {e : Input} {m : ℕ} {r t : State} (h : Moving e m r t)

def env (e : Input) (m : ℕ) (r t : State) (I : ℂ) (i : ℕ) : ℂ :=
  let v := r.slot e I
  let w := t.slot e I
  if i < 25 then diff m (v i) (w i) else
  if i < 64 then (v i).coeff 0 else
  if i % 2 = 0 then (v ((i-64)/2)).coeff 0 else
    diff m (v ((i-64)/2)) (w ((i-64)/2))

include h

theorem changeP : Change m r.p t.p 0 (diff m r.P t.P) := by
  simpa only [State.p,h.st.P.1,h.st.x.1,sub_self,sub_zero,diff] using
    (h.P.ch h.pos).sub (h.x.fixed h.pos h.fixed)

theorem changeY {u v : Polynomial ℂ} {d : ℂ} (hd : Change m u v 1 d) :
    Change m (r.dy u) (t.dy v) 1 ((1-(m:ℂ))*d + diff m r.P t.P) := by
  have he := hd.D.add ((h.P.ch h.pos).mul hd)
  simp only [h.st.P.1,zero_add,one_mul,mul_one] at he
  rw [State.dy,State.dy,diff,show (1-(m:ℂ))*d = -(m:ℂ)*d+d by ring,add_assoc]
  exact he

theorem y₀ : Change m r.y t.y 1 (diff m r.y t.y) := by
  simpa only [h.st.y.1,diff] using h.y.ch h.pos

theorem firstP (I : ℂ) {i : ℕ} (hi : i = 5 ∨ i = 6) :
    (r.slot e I i).coeff 0 = 0 := by
  rcases hi with rfl | rfl
  · exact h.changeP.first
  exact h.changeP.D.first

theorem firstY (I : ℂ) {i : ℕ} (hi : 12 ≤ i ∧ i ≤ 14) :
    (r.slot e I i).coeff 0 = 1 := by
  obtain ⟨hl,hu⟩ := hi
  interval_cases i
  · exact h.y₀.first
  · exact (h.changeY h.y₀).first
  · exact (h.changeY (h.changeY h.y₀)).first

theorem tracks (I : ℂ) (i : ℕ) : Symbol.Tracks m (env e m r t I) (Symbol.src i)
    (r.slot e I i) (t.slot e I i) := by
  let u := env e m r t I
  have hs := h.toMatch.slot e I i
  intro _
  unfold Symbol.src
  split
  next hi =>
    rw [State.slot,State.slot,ite_eq_left hi,ite_eq_left hi]
    simpa only [Int.cast_one] using Symbol.Tracks.numP h.pos u 1 rfl
  split
  next hi =>
    subst i
    change Change m (-r.x) (-t.x) (val u (const (-1))) (val u Pair.zeroP)
    rw [num u (-1) rfl,Pair.val_zero,Int.cast_neg,Int.cast_one]
    simpa only [h.st.x.1,neg_zero] using (h.x.fixed h.pos h.fixed).neg
  split
  next hi =>
    change Change m _ _ (val u Pair.zeroP) (val u (v i))
    rw [var u i rfl,Pair.val_zero]
    unfold u env
    simp only [ite_eq_left (show i < 25 by omega)]
    exact ⟨h.pos,hs,h.firstP I hi,rfl⟩
  split
  next hi =>
    change Change m _ _ (val u (const 1)) (val u (v i))
    rw [var u i rfl,num u 1 rfl,Int.cast_one]
    unfold u env
    simp only [ite_eq_left (show i < 25 by omega)]
    exact ⟨h.pos,hs,h.firstY I hi,rfl⟩
  split
  next hi =>
    subst i
    change Change m r.h t.h (val u Pair.zeroP) (val u Pair.zeroP)
    rw [Pair.val_zero]
    exact ⟨h.pos,h.toMatch.invK,by simp [State.h],
      sub_eq_zero.mpr (h.toMatch.later.at_lt (Nat.lt_succ_self m))⟩
  split
  next hi =>
    change Change m _ _ (val u (v i)) (val u Pair.zeroP)
    rw [var u i rfl,Pair.val_zero]
    have he : r.slot e I i = t.slot e I i := by
      simp only [State.slot,show ¬i < 4 by omega,show i ≠ 4 by omega,show ¬i < 12 by omega,
        show ¬i < 19 by omega,show i ≠ 19 by omega,show i ≠ 20 by omega,show i ≠ 21 by omega,
        show i ≠ 22 by omega,show i ≠ 24 by omega,show i ≠ 39 by omega,↓reduceIte]
    unfold u env
    simp only [ite_eq_right (show ¬ i < 25 by omega),ite_eq_left hi.2]
    exact hs.fixed h.pos (by rw [he])
  change Change m _ _ (val u (v (2*i+64))) (val u (v (2*i+65)))
  rw [var u _ rfl,var u _ rfl]
  unfold u env
  simp only [ite_eq_right (show ¬2*i+64 < 25 by omega),ite_eq_right (show ¬2*i+65 < 25 by omega),
    ite_eq_right (show ¬2*i+64 < 64 by omega),ite_eq_right (show ¬2*i+65 < 64 by omega),
    ite_eq_left (show (2*i+64)%2 = 0 by omega),ite_eq_right (show ¬ (2*i+65)%2 = 0 by omega),
    show (2*i+64-64)/2 = i by omega,show (2*i+65-64)/2 = i by omega]
  exact hs.ch h.pos

theorem values (I : ℂ) :
    let u := env e m r t I
    u 5 = diff m r.P t.P ∧ u 6 = -(m:ℂ)*u 5 ∧ u 12 = diff m r.y t.y ∧
    u 13 = (1-(m:ℂ))*u 12+u 5 ∧ u 14 = (1-(m:ℂ))*u 13+u 5 ∧
    u 25 = e.params.b₂₀ ∧ u 27 = e.params.b₀₂ ∧ u 41 = e.g := by
  dsimp only
  refine ⟨h.changeP.diff,?_,rfl,?_,?_,?_,?_,?_⟩
  · rw [show env e m r t I 5 = _ from h.changeP.diff]
    exact h.changeP.D.diff
  · rw [show env e m r t I 5 = _ from h.changeP.diff]
    exact (h.changeY h.y₀).diff
  · rw [show env e m r t I 13 = _ from (h.changeY h.y₀).diff,
      show env e m r t I 5 = _ from h.changeP.diff]
    exact (h.changeY (h.changeY h.y₀)).diff
  · change (C e.params.b₂₀).coeff 0 = _; simp
  · change (C e.params.b₀₂).coeff 0 = _; simp
  · change (C e.g).coeff 0 = _; simp

theorem quad_change (I : ℂ) :
    diff m (r.quad e I) (t.quad e I) =
    qp e.g m * diff m r.P t.P + qy e.g m * diff m r.y t.y := by
  have he := Symbol.Tracks.checked h.pos (h.tracks I) Symbol.q
  obtain ⟨h5,h6,h12,h13,h14,_,_,hg⟩ := h.values I
  simp only [Symbol.Q,Form.sum,Form.sq,Form.prod,Form.val,h14,h13,h12,h6,h5,hg] at he
  push_cast at he
  refine he.trans ?_
  unfold qp qy
  ring

theorem cub_change (I : ℂ) :
    diff m (r.cub e I) (t.cub e I) =
    cp e.g m * diff m r.P t.P + cy e.g m * diff m r.y t.y := by
  have he := Symbol.Tracks.checked h.pos (h.tracks I) Symbol.c
  obtain ⟨h5,h6,h12,h13,h14,h25,h27,hg⟩ := h.values I
  have hb : e.params.b₂₀ = e.params.b₀₂-(-1/2-3*e.g) := rfl
  simp only [Symbol.C₃,Form.sum,Form.sq,Form.cube,Form.prod,Form.val,h14,h13,h12,h6,h5,
    h25,h27,hg,hb] at he
  push_cast at he
  refine he.trans ?_
  unfold cp cy
  ring

end Moving

end
end QS.ClockCurve.Curve.Mixed.Jet
