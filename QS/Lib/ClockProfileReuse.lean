module

public import QS.Lib.ClockProfileApplication
public import QS.Lib.ClockProfileShared

/-! The shared computation checks the two pivots and identifies seven
polynomials from the recurrence. This one equality supplies the inputs to
both the characteristic-zero bounds and the modular minor grids. -/

@[expose] public section

namespace QS.ClockProfile
namespace Kind

def Agrees (s : Kind) : Prop :=
  s.pivotTest ∧ s.rcTest ∧ s.rows = s.cachedRows

def agreesTest (s : Kind) : Decidable s.Agrees := by
  unfold Agrees pivotTest rcTest
  infer_instance

/-- Use exactly the plans of Trials.valid on the shared rows. -/
def cachedTrial (s : Kind) (m : Minor) : Bool :=
  let v := s.trials m
  let table := fun (u : Mode s) =>
    Matrix.of fun i j => u.shift (P.cell (s.cachedRow (m.row i)) j)
  v.total.valid m.total (table .total) &&
  v.height.valid m.height (table .height) &&
  v.alpha.valid (m.height-1) (table (.root s.aRoot)) &&
  v.beta.valid (m.height-1) (table (.root s.bRoot))

def Cached (s : Kind) : Prop :=
  ((s.cachedRows.take 5).all (fun p => p.all fun t =>
    decide (t.1.R = 0 ∧ t.1.E+t.1.c+t.1.F ≤ 2)) = true ∧
   (s.cachedRows.drop 5).all (fun p => p.all fun t =>
    decide (t.1.R = 0 ∧ t.1.E+t.1.c+t.1.F ≤ 3)) = true) ∧
  (∀ i, P.test (s.cachedRow i)) ∧ s.cachedTrial .f = true ∧
    s.cachedTrial .h = true ∧ s.cachedTrial .k = true

def cachedTest (s : Kind) : Decidable s.Cached := by
  unfold Cached P.test
  infer_instance

theorem Agrees.checked {s : Kind} (h : s.Agrees) (hc : s.Cached) : s.Checked := by
  refine ⟨h.1,h.2.1,?_⟩
  unfold degreeTest cellTest Trials.valid Mode.table
  rw [h.2.2,row_eq_cached h.2.2]
  exact hc

/-- The two applications use the same seven equalities even at the exceptional values of D and for
both values of the quadratic root. -/
theorem Agrees.apply_both {s : Kind} (h : s.Agrees) (hc : s.Cached)
    (hp : s.row = s.cachedRow → s.Projection) : s.Checked ∧ s.Projection :=
  ⟨h.checked hc,hp (row_eq_cached h.2.2)⟩

end Kind
end QS.ClockProfile
