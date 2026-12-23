module

public import QS.Proofs.CoreZeroBalance
public import QS.Proofs.CoreZeroClosure
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The tangential strain identity supplies the requisite derivative losses. No sign or nonvanishing
of the pressure derivative is used. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section

namespace Table.Rows

variable {p : Table} (r : p.Rows)

/-- A and C here are doubled, B is the mixed meridional strain
also doubled. g and k are the two inclinations. -/
structure Strain (M : ℕ) where
  T : Signal
  g : Series
  k : Series
  A : Series
  B : Series
  C : Series
  E : Series
  F : Series
  G : Series
  ht : Tilt g T
  kt : Tilt k T
  a : ∀ i j p', shadow (A i j p') = 2*p.a i j p'
  b : ∀ i j p', shadow (B i j p') = p.b i j p'
  c : ∀ i j p', shadow (C i j p') = 2*p.c i j p'
  e : ∀ i j p', shadow (E i j p') = 2*r.E i j p'
  f : ∀ i j p', shadow (F i j p') = r.F i j p'
  w : ∀ i j p', shadow (G i j p') = r.G i j p'
  ba : Budget A T M
  bb : Budget B T M
  bc : Budget C T M
  ff : ∀ i j p', wt i j p' ≤ M+3 → Small (T * F i j p')
  gg : ∀ i j p', wt i j p' ≤ M+3 → Small (T * G i j p')
  Frow : Balance F g A k B M
  Grow : Balance G g B k C M
  Erow : Balance E g F k G (M+1)

namespace Strain

variable {M m : ℕ} {r} (s : r.Strain M)

theorem bf : Budget s.F s.T (M+1) :=
  ⟨fun i j p h => s.Frow.bounded s.ht s.kt s.ba s.bb i j p (by omega),s.ff⟩

theorem bg : Budget s.G s.T (M+1) :=
  ⟨fun i j p h => s.Grow.bounded s.ht s.kt s.bb s.bc i j p (by omega),s.gg⟩

theorem low (l : m ≤ M) (d : p.Down m) :
    Faint s.A m ∧ Faint s.B m ∧ Faint s.C m := by
  have a (i j k : ℕ) (le : wt i j k+4 ≤ m) :
      p.a i j k = 0 ∧ p.b i j k = 0 ∧ p.c i j k = 0 := by
    have x := d (i+1) j k (by unfold wt at *; omega)
    have y := d i (j+1) k (by unfold wt at *; omega)
    have z := d i j k (by omega)
    simp only [Table.a,Table.b,Table.c,x.1,x.2,y.1,y.2,z.1,z.2,mul_zero,add_zero,and_self]
  refine ⟨fun i j k h => ?_,fun i j k h => ?_,fun i j k h => ?_⟩
  · rw [← (s.ba.near i j k (by omega)).zero_iff,s.a,(a i j k h).1,mul_zero]
  · rw [← (s.bb.near i j k (by omega)).zero_iff,s.b,(a i j k h).2.1]
  · rw [← (s.bc.near i j k (by omega)).zero_iff,s.c,(a i j k h).2.2,mul_zero]

theorem mixed (l : m ≤ M) (i j k : ℕ) (e : wt i j k ≤ m+1) (d : p.Down m ∨ i+j<3) :
    Small (s.F i j k) ∧ Small (s.G i j k) := by
  exact ⟨s.Frow.clear s.ht s.kt s.ba s.bb i j k e l
    (d.imp_left fun h => ⟨(s.low l h).1,(s.low l h).2.1⟩),
    s.Grow.clear s.ht s.kt s.bb s.bc i j k e l (d.imp_left fun h => (s.low l h).2)⟩

include s in
theorem quiet (l : m ≤ M) (d : p.Down m ∨ m ≤ 5) : r.Quiet m := by
  have low (i j k) (e : wt i j k + 4 ≤ m+1) := s.mixed l i j k (by omega)
    (d.imp_right fun _ => by unfold wt at *; omega)
  constructor
  · intro i j k e
    have h := s.Erow.clear s.ht s.kt s.bf s.bg i j k (m := m+1) e (by omega)
      (.inl ⟨fun a b c l => (low a b c l).1,fun a b c l => (low a b c l).2⟩)
    apply cancel_two
    rw [← s.e,mul_zero]
    exact h.shadow_zero
  · intro i j k e h
    rw [← s.f,← s.w]
    exact ⟨(s.mixed l i j k e h).1.shadow_zero,(s.mixed l i j k e h).2.shadow_zero⟩

include s in
theorem cancel (le : 5 ≤ M) : r.Cancel M := by
  refine ⟨fun _ l d => s.quiet l d,?_⟩
  intro a c
  have f := s.Frow.last s.ht s.kt s.ba s.bb 0 3 (by decide) le
  have g := s.Grow.last s.ht s.kt s.bb s.bc 1 2 (by decide) le
  rw [s.a,s.b,s.f,a,mul_zero,mul_zero,add_zero] at f
  rw [s.b,s.c,s.w,c,mul_zero,mul_zero,add_zero] at g
  refine ⟨shadow (s.k 0 3 0) - shadow (s.g 1 2 0),?_,?_⟩
  · rw [eq_neg_of_add_eq_zero_left f,eq_neg_of_add_eq_zero_left g]
    ring
  · simpa only [sub_zero] using (s.kt.still 0 3 (by decide)).sub (s.ht.still 1 2 (by decide))

end Strain
end Table.Rows

end

end QS.CoreZero.Cylinder
