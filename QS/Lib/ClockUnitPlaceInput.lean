module

public import QS.Lib.ClockUnitPlaceCone
public import QS.Lib.ClockUnitPlaceSample
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Supply the scaled input values for an arbitrary one of the checked tests. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

open Slice (Pair)
open Form

variable {j : ℂ} {X : ℕ → ℂ} {l : Scales} {R : Weights}

theorem slots_of {w : Window} {h k : Parts} (hf : formed h k = true)
    (hx : w.rel (u.x * w.l.atG R.p) (h.x.val X) (k.x.val X))
    (hp : ∀ i ≤ 6, w.rel ((derivative ℂ)^[i] u.p * (w.l.atG R.p * w.l.t^i))
      ((h.p i).val X) ((k.p i).val X))
    (hy : ∀ i ≤ 6, w.rel ((derivative ℂ)^[i] y * (w.l.atG R.y * w.l.t^i))
      ((h.y i).val X) ((k.y i).val X))
    (ho : ∀ i, i < 4 ∨ 19 ≤ i ∧ i < 40 →
      w.rel (values u j y i) ((h.other i).val X) ((k.other i).val X)) :
    Input w X (codes h k) R (values u j y) := by
  intro i hi
  obtain ⟨hh,hk⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hf i (List.mem_range.mpr hi))
  rw [codes,Slice.Lift.packed_eval _ hh,Slice.Lift.packed_eval _ hk]
  by_cases h₄ : i = 4
  · subst i; exact hx
  by_cases h₅ : 5 ≤ i ∧ i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega,← Tilt.taylor_iter] at he
    rw [values,ite_eq_right (by omega : ¬(12 ≤ i ∧ i < 19)),
      ite_eq_left (by omega : i < 39),he,Weights.wt,ite_eq_right h₄,ite_eq_left h₅,
      w.l.add,w.l.plain,zpow_natCast]
    simp only [Parts.atI,ite_eq_right h₄,ite_eq_left h₅]
    exact hp _ (by omega)
  by_cases h₁₂ : 12 ≤ i ∧ i < 19
  · simp only [values,Parts.atI,Weights.wt,ite_eq_right h₄,ite_eq_right h₅,ite_eq_left h₁₂,
      w.l.add,w.l.plain,zpow_natCast]
    exact hy _ (by omega)
  by_cases h₄₀ : 40 ≤ i
  · simp only [values,Parts.atI,Weights.wt,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₁₂,
      ite_eq_left h₄₀,ite_eq_right (by omega : ¬ i < 39),ite_eq_right (by omega : i ≠ 39),
      w.l.add,w.l.plain,zpow_natCast]
    exact hy _ (by omega)
  simp only [Parts.atI,Weights.wt,ite_eq_right h₄,ite_eq_right h₅,ite_eq_right h₁₂,
    ite_eq_right h₄₀,w.l.plain,zpow_zero,mul_one]
  exact ho i (by omega)

theorem jet_eval (X : ℕ → ℂ) (μ d a : Form) (i : ℕ) :
    (jetF μ d a i).val X = jet (μ.val X) (d.val X) (a.val X) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [jetF,jet,val,ih,val]
    have he : (inc d i).val X = d.val X + i := by
      cases i with
      | zero => simp [inc]
      | succ i => simp [inc,val]
    rw [he]

theorem Scales.nonzero (l : Scales) (g : Grade) : l.atG g ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ l.nt) (zpow_ne_zero _ l.np))
    (zpow_ne_zero _ l.nq)

def env (w : Sample u v) (j : ℂ) (x p y a b μ : ℂ) (i : ℕ) : ℂ :=
  if i = 4 then x else if i = 5 then p else if i = 6 then y else
  if i = 7 then a else if i = 8 then b else if i = 9 then μ else w.base j i

namespace Face

variable {w : Sample u v} {f : Face} {e : ℕ → ℂ}

structure Data (w : Sample u v) (l : Scales) (j : ℂ) (e : ℕ → ℂ) (f : Face) : Prop where
  sign : f.sign = true → j^2 = -1
  member : f ∈ allFaces
  good : Allows v l f.g
  base : ∀ i, i < 4 ∨ 19 ≤ i ∧ i < 40 → e i = w.base j i
  rate : At v (l.t/w.t) (f.μ.val e)
  po : f.μ.val e ≠ 0 → (v.o (l.atG f.R.p):ℂ) = f.a.val e * w.θ
  yo : f.μ.val e ≠ 0 → (v.o (l.atG f.R.y):ℂ) = f.b.val e * w.θ
  x : At v (u.x*l.atG f.R.p) (f.x.val e)
  p : At v (u.p*l.atG f.R.p) (f.p.val e)
  y : At v ((if f.sign then component u j else u.Y)*l.atG f.R.y) (f.y.val e)

theorem base_eq (w : Sample u v) (j x p y a b μ : ℂ) (i : ℕ)
    (hi : i < 4 ∨ 19 ≤ i ∧ i < 40) : env w j x p y a b μ i = w.base j i := by
  unfold env
  split_ifs <;> first | rfl | omega

theorem Data.input (h : Data w l j e f) :
    Input (leading h.good) e (codes f.hi noneP) f.R
      (values u j (if f.sign then component u j else u.Y)) := by
  refine slots_of (List.all_eq_true.mp slots _ h.member) ⟨h.x,Int.cast_zero⟩ ?_ ?_ ?_
  · intro i _
    refine ⟨?_,Int.cast_zero⟩
    rw [hi,jet_eval]
    exact w.toChart.jets u.state.2.2.2.2.1 h.p h.rate h.po (l.nonzero _) l.nt i
  · intro i _
    refine ⟨?_,Int.cast_zero⟩
    rw [hi,jet_eval]
    have hy : (if f.sign then component u j else u.Y) ∈ u.E := by
      split
      · exact component_mem _ _
      · exact u.state.2.2.2.2.2
    exact w.toChart.jets hy h.y h.rate h.yo (l.nonzero _) l.nt i
  · intro i hi
    refine ⟨?_,Int.cast_zero⟩
    rw [Face.hi,Form.val,h.base i hi]
    exact w.base_at _ _ hi

theorem Data.read (h : Data w l j e f)
    {d : Grade} {c : Cert.CPoly} {goal factor : Form} {rules : List Packed.Rule}
    (hc : f.run d c goal factor rules = true) (hr : ∀ r ∈ rules, Packed.Rule.Holds r e)
    (he : Cert.eval (jetVars u.d u.s) c = 0) : goal.val e = 0 :=
  h.input.checked h.sign hr hc he

end Face

end

end QS.ClockCurve.Curve.UnitPlace
