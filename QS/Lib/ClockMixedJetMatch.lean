module

public import QS.Lib.ClockMixedJetSystem
import Mathlib.Tactic.Ring

/-! The normalized rows respect agreement to any order.
A change at order m in z is invisible at that order in X z. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

structure Match (m : ℕ) (r t : State) : Prop where
  x : Agree m r.x t.x
  P : Agree m r.P t.P
  y : Agree m r.y t.y
  z : Agree m r.z t.z

variable {m : ℕ} {r t : State} {e : Input} {I : ℂ}

theorem Agree.fixed {p q : Polynomial ℂ} (h : Agree m p q)
    (hm : 0 < m) (he : p.coeff m = q.coeff m) :
    Change m p q (p.coeff 0) 0 :=
  ⟨hm,h,rfl,sub_eq_zero.mpr he⟩

theorem Agree.ch {p q : Polynomial ℂ} (h : Agree m p q) (hm : 0 < m) :
    Change m p q (p.coeff 0) (p.coeff m-q.coeff m) := ⟨hm,h,rfl,rfl⟩

theorem agree_mono {p q : ℕ → Polynomial ℂ} (h : ∀ i, Agree m (p i) (q i)) (l : List ℕ) :
    Agree m (l.map p).prod (l.map q).prod := by
  induction l with
  | nil => exact Agree.refl _ _
  | cons i l ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (h i).mul ih

theorem agree_row {p q : ℕ → Polynomial ℂ} (h : ∀ i, Agree m (p i) (q i)) (l : List Term) :
    Agree m (readRow p l) (readRow q l) := by
  induction l with
  | nil => exact Agree.refl _ _
  | cons i l ih =>
    unfold readRow at *
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact ((Agree.refl _ _).mul (agree_mono h i.2)).add ih

namespace Match

variable (h : Match m r t)
include h

theorem p : Agree m r.p t.p := h.P.sub h.x

theorem invK : Agree m r.h t.h := (Agree.refl m X).mul h.z

theorem later : Agree (m+1) r.h t.h := by
  rw [Agree,State.h,State.h,← mul_sub,pow_succ']
  exact mul_dvd_mul_left _ h.z

theorem pIter (i : ℕ) : Agree m (flow^[i] r.p) (flow^[i] t.p) := by
  induction i with
  | zero => exact h.p
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.D

theorem yIter (i : ℕ) : Agree m (r.dy^[i] r.y) (t.dy^[i] t.y) := by
  induction i with
  | zero => exact h.y
  | succ i ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.D.add (h.P.mul ih)

theorem cos (e : Input) (i : ℕ) (u : ℂ) : Agree m (r.cos e i u) (t.cos e i u) :=
  ((Agree.refl m (C u)).mul (h.z.pow i)).mul (Agree.refl _ _)

theorem sin (e : Input) (i : ℕ) (u : ℂ) : Agree m (r.sin e i u) (t.sin e i u) :=
  ((Agree.refl m (C u)).mul (h.z.pow i)).mul (Agree.refl _ _)

omit h in
theorem branch {P : Prop} [Decidable P] {p q u v : Polynomial ℂ} (ha : Agree m p q)
    (hb : Agree m u v) : Agree m (if P then p else u) (if P then q else v) := by
  split <;> assumption

theorem slot (e : Input) (I : ℂ) (i : ℕ) : Agree m (r.slot e I i) (t.slot e I i) := by
  unfold State.slot
  refine branch (Agree.refl _ _) ?_
  refine branch h.x.neg ?_
  refine branch (h.pIter _) ?_
  refine branch (h.yIter _) ?_
  refine branch (h.cos _ _ _) ?_
  refine branch (h.sin _ _ _) ?_
  refine branch (h.cos _ _ _) ?_
  refine branch (h.sin _ _ _) ?_
  refine branch (h.cos _ _ _) ?_
  refine branch (Agree.refl _ _) ?_
  refine branch (Agree.refl _ _) ?_
  refine branch h.invK ?_
  exact Agree.refl _ _

theorem U : Agree m r.U t.U := by
  unfold State.U
  generalize Finset.range 7 = l
  induction l using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact Agree.refl _ _
  | @insert i l hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (((Agree.refl _ _).sub h.z).pow _).add ih

theorem body (e : Input) : Agree m (r.body e) (t.body e) :=
  (Agree.refl _ _).mul (((((Agree.refl _ _).mul ((h.p.mul h.invK).pow 2)).add
    ((Agree.refl _ _).mul (h.y.pow 2))).sub (Agree.refl _ _)).sub ((Agree.refl _ _).mul
      (((Agree.refl _ _).sub (h.x.pow 2)).add ((Agree.refl _ _).mul (h.invK.pow 4)))))

theorem H (e : Input) : Agree m (r.H e) (t.H e) := (h.U.pow 2).mul (h.body e)

theorem quad (e : Input) (I : ℂ) : Agree m (r.quad e I) (t.quad e I) :=
  agree_row (h.slot e I) _

theorem cub (e : Input) (I : ℂ) : Agree m (r.cub e I) (t.cub e I) :=
  agree_row (h.slot e I) _

theorem mix (e : Input) (I : ℂ) : Agree m (r.mix e I) (t.mix e I) :=
  agree_row (h.slot e I) _

theorem ric (st : Start e r) (hm : 0 < m) :
    (r.ric e).coeff m - (t.ric e).coeff m = ((m:ℂ)-2)*(r.x.coeff m-t.x.coeff m) := by
  have hx := h.x.ch hm
  have hh : Change m r.h t.h 0 0 := by
    simpa [State.h] using h.invK.fixed hm (h.later.at_lt (Nat.lt_succ_self m))
  have h4 : Change m (r.h^4) (t.h^4) 0 0 := by
    simpa only [show (4:ℕ) = 2*2 by decide,pow_mul,zero_pow (by decide : 2 ≠ 0),
      mul_zero] using hh.square.square
  have hl := (((((hx.D.neg.sub hx.square).add (Change.self hm 1)).sub
    ((Change.number hm (e.F*(e.g⁻¹)^2)).mul h4))).add
      (((Change.self hm 2).mul (h.y.ch hm)).mul hh)).diff
  rw [State.ric,State.ric,hl,st.x.1]
  ring

theorem link (st : Start e r) (hm : 0 < m) :
    r.link.coeff m - t.link.coeff m = (r.P.coeff m-t.P.coeff m) -
      (m:ℂ)*(r.z.coeff m-t.z.coeff m) := by
  have hz := h.z.ch hm
  rw [State.link,State.link,((hz.D.add ((h.P.ch hm).mul hz)).sub hz).diff,
    st.z.1,st.P.1]
  ring

end Match

end
end QS.ClockCurve.Curve.Mixed.Jet
