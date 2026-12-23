module

public import QS.Lib.HorizonSectionCoordinates
import Mathlib.Tactic.Ring

/-! The polynomial vector field for 14400δ in the compact coordinates.
Slots 44, 45 and 46 are evaluated by the three triangular rows. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Slice Velocity Pole.Formula

noncomputable section

def moving := [5,6,7,8,9,12,19,20,21,22,40,41,42]

def primary (i : ℕ) := i ≠ 44 ∧ i ≠ 45 ∧ i ≠ 46

namespace Flow

open Term

def X := Term.v
def C := Term.c

/-- 25 Dc. -/
def rate := add [C (-25),mul [C 25,Term.sq (X 7),Term.sq (Term.sq (X 9)),Term.sq (X 2)],
  mul [C (-25),Term.sq (X 7),Term.sq (X 2)],mul [C (-2),X 7,Term.sq (X 9),X 2,X 12]]

def field : ℕ → Term
  | 5 => times (C 576) (add [times rate (X 5),times (X 40) (X 5),mul [C (-1),X 41,X 12]])
  | 6 => mul [C 1152,add [X 5,C (-25),times (C (-1)) (X 40)],X 6]
  | 7 => mul [C 576,rate,X 7]
  | 8 => mul [C 576,add [times (C 4) (X 5),C (-100),times (C (-2)) (X 40),rate],X 8]
  | 9 => mul [C 576,plus (C 25) (times (C (-1)) (X 5)),X 9]
  | 12 => times (C 576) (add [times rate (X 12),times (X 40) (X 12),times (X 41) (X 5)])
  | 19 => mul [C (-14400),X 7,X 2,X 20]
  | 20 => mul [C 14400,X 7,X 2,X 19]
  | 21 => mul [C (-28800),X 7,X 2,X 22]
  | 22 => mul [C 28800,X 7,X 2,X 21]
  | 40 => add [mul [C 576,rate,X 40],times (C (-1152)) (Term.sq (X 40)),times (C 24) (X 44)]
  | 41 => times (C 576) (plus (times rate (X 41)) (X 42))
  | 42 => add [mul [C 1152,rate,X 42],mul [C (-2304),X 40,X 42],X 45]
  | _ => C 0

end Flow

structure System {T : Type*} [CommRing T] (Δ : Derivation ℤ T T) (X : ℕ → T)
    : Prop extends Rows X where
  flow : ∀ i ∈ moving, Δ (X i) = value X (Flow.field i)
  fixed : ∀ i, primary i → i ∉ moving → Δ (X i) = 0

variable {K : Type*} [Field K] [CharZero K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {R : Subring K} {δ : Derivation ℤ R R} {t : R}
  (p : Locus D x V) (h : Patch D x V R δ t)

private theorem value_map {T U : Type*} [CommRing T] [CommRing U] (f : T →+* U)
    (X : ℕ → T) (s : Term) : f (value X s) = value (fun i => f (X i)) s := by
  induction s <;> simp_all [value]

include p h

omit [CharZero K] in
private theorem rate_eq : value (input x) Flow.rate = 25*D (c x) := by
  have H := chart p h
  simp only [Flow.rate,add,mul,Flow.X,Flow.C,value,input,RowLift.consts,List.mem_append,List.mem_cons,true_or,or_true,ite_true,Int.cast_neg,Int.cast_ofNat]
  rw [← add_sub_cancel_right (D (c x)) 1,H.dc]
  ring

private theorem delta_eq (i : ℕ) :
    (((14400:R) • δ : Derivation ℤ R R) (coords p h i)).val =
      14400*(c x*D (input x i)) := by
  rw [smul_apply,smul_eq_mul,Subring.coe_mul,h.deriv,coords_val,show ((14400:R):K) = 14400 from map_ofNat R.subtype 14400]

-- Check the thirteen entries against the velocity equations, including both
-- pairs of transported coordinates and the pressure-free W convention.
set_option maxHeartbeats 900000 in
private theorem moving_eq (i : ℕ) (hi : i ∈ moving) :
    14400*(c x*D (input x i)) = value (input x) (Flow.field i) := by
  have H := chart p h
  have dn (n : ℕ) [n.AtLeastTwo] : D (OfNat.ofNat n) = 0 := D.map_natCast n
  have mul25 (u : K) : c x*D (25*u) = 25*(c x*D u) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dn]; ring
  have mul625 (u : K) : c x*D (625*u) = 625*(c x*D u) := by
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,dn]; ring
  have div24 (u : K) : c x*D (u/24) = c x*D u/24 := by
    rw [div_eq_mul_inv,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      Derivation.leibniz_inv,dn,smul_zero]; ring
  have hr := rate_eq p h
  simp only [moving,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [Flow.field,Flow.C,Flow.X,add,mul,value,hr,Int.cast_ofNat,Int.cast_one,Int.cast_neg,
      input,RowLift.consts,List.mem_append,List.mem_cons,true_or,or_true,ite_true,
      mul25,mul625,div24,H.du,H.dv,H.da,H.db,H.ds,H.dy,H.dw,H.dki,
      p.orbit.model.d_a,p.orbit.model.d_b,p.orbit.model.d_c,p.orbit.model.d_d]
  all_goals ring

-- Split the compact coordinate list to identify all fixed slots.
set_option maxHeartbeats 850000 in
theorem system : System ((14400:R) • δ) (coords p h) := by
  refine ⟨compact_rows p h,?_,?_⟩
  · intro i hi
    apply Subtype.ext
    rw [delta_eq,moving_eq p h _ hi]
    exact (value_map R.subtype (coords p h) _).symm
  intro i hp hf
  apply Subtype.ext
  rw [delta_eq,Subring.coe_zero]
  suffices D (input x i) = 0 by rw [this,mul_zero,mul_zero]
  unfold input
  split
  · exact D.map_one_eq_zero
  · exact D.map_one_eq_zero
  · exact D.map_one_eq_zero
  · exact D.map_natCast 25
  all_goals try exact (hf (by decide)).elim
  · exact (hp.1 rfl).elim
  · exact (hp.2.1 rfl).elim
  · exact (hp.2.2 rfl).elim
  split
  next hi =>
    rcases List.mem_append.mp hi with hs|hs
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
      rcases hs with rfl|rfl|rfl|rfl <;> exact (hf (by decide)).elim
    exact p.orbit.model.consts_ok _ hs
  exact map_zero D

end
end QS.IndependentClock.Horizon.Fiber
