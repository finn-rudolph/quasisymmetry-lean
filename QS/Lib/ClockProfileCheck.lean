module

public import QS.Data.ClockProfileLeading
import Mathlib.Algebra.Polynomial.Div

/-! The checks use the original recurrence, the three specified square
submatrices and the short lists of operations in `QS.Data.ClockProfileLeading`. The only data
needed are the entries of the column combinations and the row and column weights. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

namespace Kind

def trials : (s : Kind) → Minor → Trials s
  | fast, .f => Leading.fast_f
  | fast, .h => Leading.fast_h
  | fast, .k => Leading.fast_k
  | linear, .f => Leading.linear_f
  | linear, .h => Leading.linear_h
  | linear, .k => Leading.linear_k

/-- All tests involve only concrete arithmetic, with no complex inputs. -/
def Checked (s : Kind) : Prop :=
  s.pivotTest ∧ s.rcTest ∧ s.degreeTest ∧ s.cellTest ∧
  (s.trials .f).valid .f = true ∧ (s.trials .h).valid .h = true ∧ (s.trials .k).valid .k = true

variable {s : Kind} {z : ℂ}

theorem Checked.valid (hs : s.Checked) (m : Minor) : (s.trials m).valid m = true := by
  obtain ⟨_,_,_,_,hf,hh,hk⟩ := hs
  cases m
  · exact hf
  · exact hh
  · exact hk

theorem Checked.bounds [IsDomain s.O] (hs : s.Checked) (m : Minor) :
    (s.minor m).natDegree ≤ m.height ∧
    (∀ i, ((s.minor m).coeff i).natDegree ≤ m.total - i) ∧
    s.factor ∣ (s.minor m).coeff m.height := Trials.sound (hs.valid m)

theorem Checked.zero (hs : s.Checked) {hz : s.Root z} {x : Point}
    (h : Jet.Eight (hz.input x) x.R) (m : Minor) : hz.eval x (s.minor m) = 0 :=
  minor_zero hs.1 hs.2.2.2.1 h m

theorem monic (s : Kind) : s.factor.Monic :=
  (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)

theorem factor_degree (s : Kind) [IsDomain s.O] : s.factor.natDegree = 2 := by
  rw [factor,Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _)
    (Polynomial.X_sub_C_ne_zero _),Polynomial.natDegree_X_sub_C,Polynomial.natDegree_X_sub_C]

end Kind
end QS.ClockProfile
