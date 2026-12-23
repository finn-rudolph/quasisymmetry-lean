module

public import QS.Lib.ClockOrdinaryPoleLift
public import QS.Lib.ClockOrdinaryPoleEdge
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lift the four oscillator pairs at the same time as the three
normalized unknowns. Their variation at a first fractional exponent
vanishes because their differential equations carry one extra q. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

open Pressure

abbrev Ix := Fin 3 ⊕ Fin 4 × Bool

def pair (i : Fin 4) : ℕ × ℕ := ![(1,1),(2,2),(3,1),(3,3)] i

theorem ok (i : Fin 4) : (pair i).1 ≤ 4 ∧ TransportPairs.slot (pair i).1 (pair i).2 := by
  fin_cases i <;> unfold TransportPairs.slot <;> decide

def modeAt (u : Curve) (i : Fin 4) (b : Bool) :=
  if b then u.sinMode (pair i).1 (pair i).2 else u.cosMode (pair i).1 (pair i).2

def vec (u : Curve) : Ix → Ser
  | .inl i => ![u.x/u.k,u.P/u.k,u.Y/u.k] i
  | .inr (i,b) => modeAt u i b

theorem vec_mem (u : Curve) (j : Ix) : vec u j ∈ u.E := by
  rcases j with i|⟨i,b⟩
  · fin_cases i
    · exact div_mem u.state.2.2.2.1 u.state.1
    · exact div_mem (P_mem u) u.state.1
    exact div_mem u.state.2.2.2.2.2 u.state.1
  have hh := u.modes (ok i).1 (ok i).2
  cases b
  · exact hh.1
  exact hh.2

variable {u : Curve} {v : Place} {r X : ℂ}

theorem initial_values {U : ℂ} (h : OrdinaryPole u v) (hx : Near v (u.x/u.k) X) (hp : Near v (u.P/u.k) r)
    (hy : Near v (u.Y/u.k) U) :
    ∃ a : Ix → ℂ, (∀ i, Near v (vec u i) (a i)) ∧ a (.inl 0) = X ∧
      a (.inl 1) = r ∧ a (.inl 2) = U := by
  have hv (i : Fin 4 × Bool) : vec u (.inr i) ∈ v.reg := by
    obtain ⟨i,b⟩ := i
    have hh := h.mode _ _ (ok i).1 (ok i).2
    cases b
    · exact hh.1
    exact hh.2
  choose z hz using fun i => h.value (vec_mem u (.inr i)) (hv i)
  refine ⟨Sum.elim ![X,r,U] z,?_,rfl,rfl,rfl⟩
  rintro (i|i)
  · fin_cases i
    · exact hx
    · exact hp
    exact hy
  exact hz i

theorem kill_mode (f : Gap u v) (hr : r ≠ 0) {b : ℂ}
    (hp : f.Has (u.P/u.k) r b) {x y : Ser} {a s d t μ : ℂ}
    (hm : x ∈ u.E) (he : derivative ℂ x = c μ*y)
    (hx : f.Has x a s) (hy : f.Has y d t) : s = 0 := by
  have hh := (hx.D hm).mul hp
  have hg := ((f.const μ).mul hy).mul f.phase
  rw [show derivative ℂ x / u.P * (u.P / u.k) = c μ*y*q u by
    rw [he,q]; have hP := nP u; field_simp] at hh
  simp only [zero_mul,zero_add,mul_zero,add_zero] at hh hg
  have hne : f.speed ≠ 0 := by
    rw [Gap.speed]
    exact neg_ne_zero.mpr (Rat.cast_ne_zero.mpr (by simpa using f.off 0))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp (hh.unique hg)).resolve_right hr)).resolve_left hne

theorem mode_zero (f : Gap u v) (hr : r ≠ 0) {a b : Ix → ℂ}
    (hp : f.Has (u.P/u.k) r (b (.inl 1))) (hh : ∀ i, f.Has (vec u i) (a i) (b i))
    (i : Fin 4) (j : Bool) : b (.inr (i,j)) = 0 := by
  obtain ⟨da,db⟩ := oscillator_D u.hr u.hs (ok i).1 (ok i).2
  cases j
  · exact kill_mode f hr hp (vec_mem u (.inr (i,false)))
      (μ := -((pair i).2 * u.n)) (by rw [map_neg]; exact da)
      (hh (.inr (i,false))) (hh (.inr (i,true)))
  exact kill_mode f hr hp (vec_mem u (.inr (i,true)))
    (μ := (pair i).2 * u.n) db (hh (.inr (i,true))) (hh (.inr (i,false)))

def pick (i : ℕ) : Ix := .inr (if i = 19 then (0,false) else if i = 20 then (0,true) else
  if i = 21 then (1,false) else if i = 22 then (1,true) else if i = 23 then (2,false) else (3,false))

theorem pick_eq (u : Curve) (i : ℕ) (hi : 19 ≤ i) (hj : i < 25) :
    jetVars u.d u.s i = vec u (pick i) := by interval_cases i <;> rfl

end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
