module

public import QS.Lib.ActiveClockFieldSupports
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Identify the part of the Q₂ row involving the tilt, the polar rates
or the oscillators. The test for the remainder runs on the original packed
row with the displayed expression subtracted. -/

@[expose] public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed Cert RowLift

noncomputable section

def ground := [0,1,2,3,5,12,25,26,27,28,29,30,35,36,37,43]

def profile := plus (plus (plus (const 2) (times (const (-4)) (v 25)))
  (times (const 2) (v 27))) (neg (v 37))

def linearX :=
  plus (plus (plus (prod [const (-6), sq (v 0), v 5]) (prod [const (-4), G, v 5]))
    (prod [const 4, sq (v 35), v 5]))
    (plus (prod [const 6, sq (v 0), v 2, v 26]) (prod [const 12, v 12, v 26]))

def linearA := plus (prod [const 2, sq (v 0), v 5])
  (plus (prod [const (-4), G, v 4]) (prod [const (-16), G, v 5]))

def linearW := plus (prod [const 4, sq (v 1), v 2, G]) (prod [const 2, sq (v 0), v 12])

def angularPart := plus
  (plus (prod [profile, sq (v 0), sq (v 4)]) (times linearX (v 4)))
  (plus (times (const 2) (plus (times (v 5) (v 19)) (times (v 2) (v 20))))
    (plus (times linearA A) (neg (times linearW W))))

def tailQ := plus (q (raw [])) (neg angularPart)

theorem tail_check : tailQ.ok = true ∧ uses tailQ ground = true := by decide +kernel

variable {F K : Type*} [Field F] [Field K] [Algebra F K] {x : ℕ → K} {δ : Derivation ℤ K K}

theorem val_mem (E : IntermediateField F K) {r : Packed} {is : List ℕ}
    (h : uses r is = true) (hx : ∀ i ∈ is, x i ∈ E) : val x r ∈ E := by
  have hm : ∀ s ∈ r.terms, (s.1 : K) * mono x s.2 ∈ E := by
    intro s hs
    apply E.mul_mem (intCast_mem _ _)
    rw [mono_eq_prod _ (le_refl s.2)]
    refine prod_mem fun i _ => ?_
    by_cases hi : digit s.2 i = 0
    · rw [hi, pow_zero]; exact one_mem _
    exact pow_mem (hx _ (suppOk_spec h i (term_support hs hi))) _
  change eval x r.terms ∈ E
  clear h
  revert hm
  induction r.terms with
  | nil => intro _; rw [eval_nil]; exact zero_mem _
  | cons s l ih =>
    intro hm
    rw [eval_cons]
    exact E.add_mem (hm _ List.mem_cons_self) (ih (fun _ ht => hm _ (List.mem_cons_of_mem _ ht)))

def d (x : ℕ → K) := 2 - 4*x 25 + 2*x 27 - x 37
def g (x : ℕ → K) := x 5 ^ 2 + x 12 ^ 2
def k (x : ℕ → K) := x 0 ^ 2
def n (x : ℕ → K) := x 1 ^ 2 * x 2
def rhs (x : ℕ → K) :=
  d x*k x*x 4^2 + ((-6*k x-4*g x+4*x 35^2)*x 5+6*k x*x 2*x 26+12*x 12*x 26)*x 4 +
    2*(x 5*x 19+x 2*x 20) + (2*k x*x 5-4*g x*x 4-16*g x*x 5)*x 40 -
    (4*n x*g x+2*k x*x 12)*x 41

theorem angular_val (x : ℕ → K) : Gives x angularPart (rhs x) := by
  have u := (num x 2).add ((num x (-4)).mul (var x 25)) |>.add
    ((num x 2).mul (var x 27)) |>.add (var x 37).neg
  have v₀ := (var x 0).square
  have h := Orbit.G_val x
  have l := ((num x (-6)).mul (v₀.mul (var x 5))).add
    ((num x (-4)).mul (h.mul (var x 5))) |>.add
    ((num x 4).mul ((var x 35).square.mul (var x 5))) |>.add
    (((num x 6).mul (v₀.mul ((var x 2).mul (var x 26)))).add
      ((num x 12).mul ((var x 12).mul (var x 26))))
  have a := ((num x 2).mul (v₀.mul (var x 5))).add
    (((num x (-4)).mul (h.mul (var x 4))).add ((num x (-16)).mul (h.mul (var x 5))))
  have w := ((num x 4).mul ((var x 1).square.mul ((var x 2).mul h))).add
    ((num x 2).mul (v₀.mul (var x 12)))
  have e := ((u.mul (v₀.mul (var x 4).square)).add (l.mul (var x 4))).add
    (((num x 2).mul (((var x 5).mul (var x 19)).add ((var x 2).mul (var x 20)))).add
      ((a.mul (var x 40)).add (w.mul (var x 41)).neg))
  intro ht
  refine (e ht).trans ?_
  unfold rhs d g k n
  push_cast
  ring

theorem row (h : Orbit x δ) :
    8*g x*x 44 + rhs x + val x tailQ = 0 := by
  have hq := substs_val (raw jet_Q2_0) (h.lower_val (var x 44))
  have he := hq.of_check
    ((show Gives x (q (raw [])) (val x (q (raw []))) from fun _ => rfl).add
      ((num x 8).mul ((Orbit.G_val x).mul (var x 44)))) q_pivot
  change eval x jet_Q2_0 = _ at he
  rw [h.rows.q] at he
  push_cast at he
  have hf := ((show Gives x (q (raw [])) (val x (q (raw []))) from fun _ => rfl).add
    (angular_val x).neg) tail_check.1
  change val x tailQ = _ at hf
  unfold g
  linear_combination hf - he

end

end QS.IndependentClock.Conic
