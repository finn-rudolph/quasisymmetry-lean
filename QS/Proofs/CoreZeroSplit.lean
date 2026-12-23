module

public import QS.Proofs.CoreZeroShadow
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A form of Leibniz's rule that avoids multinomial coefficients. Separate the term with every
derivative on the first factor. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


abbrev Series := ℕ → ℕ → ℕ → Signal

variable {f g T : Signal}

theorem Bound.add (h : Bound f) (k : Bound g) : Bound (f+g) := IsBigO.add h k
theorem Bound.sub (h : Bound f) (k : Bound g) : Bound (f-g) := IsBigO.sub h k
theorem Bound.neg (h : Bound f) : Bound (-f) := IsBigO.neg_left h

theorem Small.add (h : Small f) (k : Small g) : Small (f+g) := by
  simpa only [zero_add] using! Tendsto.add h k

theorem Small.sub (h : Small f) (k : Small g) : Small (f-g) := by
  simpa only [sub_self] using! Tendsto.sub h k

theorem Small.neg (h : Small f) : Small (-f) := by
  simpa only [neg_zero] using! Tendsto.neg h

theorem Small.congr (h : Small f) (e : f =ᶠ[sweep] g) : Small g := Tendsto.congr' e h
theorem Bound.congr (h : Bound f) (e : f =ᶠ[sweep] g) : Bound g :=
  IsBigO.congr' h e (EventuallyEq.refl _ _)

theorem Small.times (h : Small (T*g)) (r : f =O[sweep] T) : Small (f*g) := by
  apply (isLittleO_one_iff ℝ).mp
  have e : (f*g) =O[sweep] (T*g) := r.mul (isBigO_refl _ _)
  exact e.trans_isLittleO ((isLittleO_one_iff ℝ).mpr h)

structure AddTest (P : Signal → Prop) : Prop where
  zero : P 0
  add : ∀ {f g}, P f → P g → P (f+g)
  congr : ∀ {f g}, P f → f =ᶠ[sweep] g → P g

theorem test_small : AddTest Small :=
  ⟨tendsto_const_nhds,Small.add,Small.congr⟩

theorem test_bound : AddTest Bound := ⟨isBigO_zero _ _,Bound.add,Bound.congr⟩

def Split (x y z : Series) : Prop :=
  ∀ i j k, ∀ P, AddTest P →
    (∀ a b c d e f, a+d=i → b+e=j → c+f=k → 0 < wt d e f →
      P (x a b c * y d e f)) → P (z i j k - x i j k * y 0 0 0)

theorem Split.all {x y z : Series} (s : Split x y z) (i j k) {P} (t : AddTest P)
    (h : ∀ a b c d e f, a+d=i → b+e=j → c+f=k → P (x a b c * y d e f)) :
    P (z i j k) := by
  simpa only [sub_add_cancel] using t.add
    (s i j k P t (fun _ _ _ _ _ _ e r l _ => h _ _ _ _ _ _ e r l))
    (h i j k 0 0 0 rfl rfl rfl)

/-- T controls low-weight inclination derivatives and is small against
all the unnormalized higher strain derivatives after division by H. -/
structure Tilt (x : Series) (T : Signal) : Prop where
  bounded : ∀ i j k, Bound (x i j k)
  first : ∀ i j k, wt i j k ≤ 2 → x i j k =O[sweep] T
  vanish : ∀ i j k, i+j < 3 → Small (x i j k)
  still : ∀ i j, i+j = 3 → Diff (shadow (x i j 0)) 0

structure Budget (y : Series) (T : Signal) (M : ℕ) : Prop where
  near : ∀ i j k, wt i j k + 2 ≤ M → Bound (y i j k)
  far : ∀ i j k, wt i j k ≤ M+2 → Small (T*y i j k)

namespace Split

variable {x y z : Series} {T : Signal} {m M : ℕ}

/-- Applying one inclination gains a slot even before using lower order vanishing. -/
theorem gain (s : Split x y z) (hx : Tilt x T) (hy : Budget y T M)
    (i j k : ℕ) (l : wt i j k ≤ M+1) : Bound (z i j k) := by
  apply s.all i j k test_bound
  intro a b c d e f ha hb hc
  by_cases h : wt a b c ≤ 2
  · exact ((hy.far d e f (by unfold wt at *; omega)).times (hx.first _ _ _ h)).bound
  exact (hx.bounded _ _ _).mul (hy.near _ _ _ (by unfold wt at *; omega))

theorem clear (s : Split x y z) (hx : Tilt x T) (hy : Budget y T M)
    (i j k : ℕ) (l : wt i j k ≤ m+1) (le : m ≤ M)
    (low : (∀ d e f, wt d e f + 4 ≤ m → Small (y d e f)) ∨ i+j < 3) :
    Small (z i j k) := by
  apply s.all i j k test_small
  intro a b c d e f ha hb hc
  by_cases h : wt a b c ≤ 2
  · exact (hy.far d e f (by unfold wt at *; omega)).times (hx.first _ _ _ h)
  by_cases h' : a+b < 3
  · exact (hx.vanish a b c h').mul (hy.near _ _ _ (by unfold wt at *; omega))
  rw [mul_comm]
  exact ((low.resolve_right (by omega)) _ _ _ (by unfold wt at *; omega)).mul
    (hx.bounded _ _ _)

theorem last (s : Split x y z) (hx : Tilt x T) (hy : Budget y T M)
    (i j : ℕ) (l : i+j = 3) (le : 5 ≤ M) :
    shadow (z i j 0) = shadow (x i j 0) * shadow (y 0 0 0) := by
  rw [← shadow_mul (hx.bounded _ _ _) (hy.near _ _ _ (by unfold wt; omega)),
    ← sub_eq_zero,← map_sub]
  apply Small.shadow_zero
  apply s _ _ _ Small test_small
  intro a b c d e f ha hb hc pos
  by_cases h : wt a b c ≤ 2
  · exact (hy.far d e f (by unfold wt at *; omega)).times (hx.first _ _ _ h)
  exact (hx.vanish a b c (by unfold wt at *; omega)).mul
    (hy.near _ _ _ (by unfold wt at *; omega))

end Split

end

end QS.CoreZero.Cylinder
