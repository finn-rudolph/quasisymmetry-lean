module

public import QS.Lib.AlgLargeTiltWaves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Quadratic products at the cubic weight. The leading coefficients
at weights six and twelve obey the ordinary two-term product rule
when read at weight eighteen. -/

@[expose] public section

namespace QS.LargeTilt.Probe

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {I : Ideal A} {χ : A →ₐ[ℂ] ℂ} {E : Derivation ℂ A A}
  {x y : A} {a b c d : ℂ} {k l : ℤ}

structure Mode (g : Probe I χ E) (x : A) (k : ℤ) (a b : ℂ) : Prop where
  bound : k ≤ 7
  top : k = 6 ∨ a = 0
  first : g.Band 1 6 x a
  next : g.Band 2 12 (E x-(k:ℂ) • x) ((12-k)*b)

inductive Lift (g : Probe I χ E) : A → ℂ → ℂ → Prop
  | ofMode {x : A} {k : ℤ} {a b : ℂ} : Mode g x k a b → Lift g x a b
  | add {x y : A} {a b c d : ℂ} : Lift g x a b → Lift g y c d → Lift g (x+y) (a+c) (b+d)
  | scale {x : A} {a b : ℂ} (s : ℂ) : Lift g x a b → Lift g (s • x) (s*a) (s*b)

variable {g : Probe I χ E}

theorem Mode.product (u : Mode g x k a b) (v : Mode g y l c d) :
    g.read 3 18 (x*y) (a*d+b*c) := by
  apply Observe.step ((k:ℂ)+l)
  · intro h
    have e : (18:ℤ) = k+l := by exact_mod_cast h
    have := u.bound
    have := v.bound
    omega
  have e := Observe.add (u.first.mul v.next).read (u.next.mul v.first).read
  change g.read 3 18 (x*(E y-(l:ℂ) • y)+(E x-(k:ℂ) • x)*y)
    (a*((12-l)*d)+(12-k)*b*c) at e
  convert e using 1
  · rw [E.leibniz,smul_eq_mul,smul_eq_mul,Algebra.smul_def,Algebra.smul_def,Algebra.smul_def,
      map_add]; ring
  rcases u.top with h|h <;> rcases v.top with h'|h' <;> rw [h,h'] <;> push_cast <;> ring

namespace Lift

theorem first (u : g.Lift x a b) : g.Band 1 6 x a := by
  induction u with
  | ofMode m => exact m.first
  | add _ _ u v => exact u.add v
  | scale s _ v => exact v.scale s

theorem mode_mul (u : Mode g x k a b) (v : g.Lift y c d) :
    g.read 3 18 (x*y) (a*d+b*c) := by
  induction v with
  | ofMode m => exact u.product m
  | add _ _ l r => rw [mul_add]; convert Observe.add l r using 1; ring
  | scale s _ l => rw [mul_smul_comm]; convert Observe.scale l s using 1; ring

theorem product (u : g.Lift x a b) (v : g.Lift y c d) :
    g.read 3 18 (x*y) (a*d+b*c) := by
  induction u with
  | ofMode m => exact mode_mul m v
  | add _ _ l r => rw [add_mul]; convert Observe.add l r using 1; ring
  | scale s _ l => rw [smul_mul_assoc]; convert Observe.scale l s using 1; ring

theorem neg (u : g.Lift x a b) : g.Lift (-x) (-a) (-b) := by simpa using u.scale (-1)

theorem sub (u : g.Lift x a b) (v : g.Lift y c d) : g.Lift (x-y) (a-c) (b-d) :=
  by simpa only [sub_eq_add_neg] using u.add v.neg

theorem scalar (u : g.Lift x a b) (s : ℂ) :
    g.Lift (algebraMap ℂ A s*x) (s*a) (s*b) := by rw [← Algebra.smul_def]; exact u.scale _

end Lift
end
end QS.LargeTilt.Probe
