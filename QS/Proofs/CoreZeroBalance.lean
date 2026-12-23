module

public import QS.Proofs.CoreZeroSplit
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Transfer from bounds on the inclination and the meridional strains to the three angular strain
rows. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


def Balance (z g x k y : Series) (M : ℕ) : Prop :=
  ∃ gx ky, Split g x gx ∧ Split k y ky ∧
    ∀ i j p, wt i j p ≤ M+1 → Small (z i j p + gx i j p + ky i j p)

def Faint (x : Series) (m : ℕ) : Prop :=
  ∀ i j k, wt i j k + 4 ≤ m → Small (x i j k)

namespace Balance

variable {z g x k y : Series} {T : Signal} {M m : ℕ}

theorem bounded (h : Balance z g x k y M) (hg : Tilt g T) (hk : Tilt k T)
    (hx : Budget x T M) (hy : Budget y T M)
    (i j p : ℕ) (l : wt i j p ≤ M+1) : Bound (z i j p) := by
  obtain ⟨gx,ky,a,b,e⟩ := h
  have h₁ := a.gain hg hx i j p l
  have h₂ := b.gain hk hy i j p l
  simpa only [add_sub_cancel_right] using (((e i j p l).bound.sub h₂).sub h₁)

theorem clear (h : Balance z g x k y M) (hg : Tilt g T) (hk : Tilt k T)
    (hx : Budget x T M) (hy : Budget y T M)
    (i j p : ℕ) (l : wt i j p ≤ m+1) (le : m ≤ M)
    (r : Faint x m ∧ Faint y m ∨ i+j<3) : Small (z i j p) := by
  obtain ⟨gx,ky,a,b,e⟩ := h
  have h₁ := a.clear hg hx i j p l le (r.imp_left And.left)
  have h₂ := b.clear hk hy i j p l le (r.imp_left And.right)
  simpa only [add_sub_cancel_right] using (((e i j p (by omega)).sub h₂).sub h₁)

theorem last (h : Balance z g x k y M) (hg : Tilt g T) (hk : Tilt k T)
    (hx : Budget x T M) (hy : Budget y T M)
    (i j : ℕ) (l : i+j=3) (le : 5 ≤ M) :
    shadow (z i j 0) + shadow (g i j 0)*shadow (x 0 0 0) +
      shadow (k i j 0)*shadow (y 0 0 0) = 0 := by
  obtain ⟨gx,ky,a,b,e⟩ := h
  rw [← a.last hg hx _ _ l le,← b.last hk hy _ _ l le,← map_add,← map_add]
  exact (e _ _ _ (by unfold wt; omega)).shadow_zero

end Balance

end

end QS.CoreZero.Cylinder
