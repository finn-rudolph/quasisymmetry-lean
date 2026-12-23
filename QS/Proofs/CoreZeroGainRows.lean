module

public import QS.Proofs.CoreZeroGainMeasure
public import QS.Proofs.CoreZeroGainScales
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! From pointwise estimates at the fixed fit to uniform estimates
for one period. The extra summand in lower permits errors bounded
by M₄ times an absolutely bounded quantity. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter

noncomputable section

structure Bound (f : Wave) (A : ℝ) : Prop where
  cont : ContinuousOn f time
  bound : length f ≤ A

namespace Bound

variable {f g : Wave} {A B c : ℝ}

theorem self (h : ContinuousOn f time) : Bound f (length f) := ⟨h,le_rfl⟩

theorem more (h : Bound f A) (k : A ≤ B) : Bound f B := ⟨h.cont,h.bound.trans k⟩

theorem mul (h : Bound f A) (hc : 0 ≤ c) :
    Bound (fun t => c*f t) (c*A) :=
  ⟨continuousOn_const.mul h.cont,by
    rw [scale,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left h.bound hc⟩

theorem abs (h : Bound f A) : Bound (fun t => |f t|) A := by
  exact ⟨h.cont.abs,(abs_length f).le.trans h.bound⟩

theorem add (h : Bound f A) (k : Bound g B) :
    Bound (fun t => f t+g t) (2*(A+B)) :=
  ⟨h.cont.add k.cont,(add_bound h.cont k.cont).trans
    (mul_le_mul_of_nonneg_left (add_le_add h.bound k.bound) (by norm_num))⟩

theorem pair (h : Bound f (c*A)) (k : Bound g (c*B)) :
    Bound (fun t => f t+g t) (2*c*(A+B)) :=
  (h.add k).more (le_of_eq (by ring))

theorem under (k : Bound g B) (h : ContinuousOn f time)
    (p : ∀ t ∈ time, |f t| ≤ g t) : length f ≤ B :=
  (mono h k.cont p).trans k.bound

theorem above (k : Bound g B) (h : ContinuousOn f time)
    (hc : 0 ≤ c) (p : ∀ t ∈ time, c*|f t| ≤ g t) : c*length f ≤ B := by
  have d := k.under (f := fun t => c*f t) (continuousOn_const (c := c) |>.mul h) (fun t ht => by
    rw [abs_mul,abs_of_nonneg hc]
    exact p t ht)
  rwa [scale,abs_of_nonneg hc] at d

end Bound

namespace Run

variable (r : Run)

def overhead := 2*(1+length (fun _ => 1))

theorem one_le_overhead : 1 ≤ overhead := by
  unfold overhead
  linarith [pos (fun _ => 1)]

theorem budget (j i) : Bound (r.lower j i) (overhead * r.mass (j-1) i) := by
  have a : Bound (r.jets (j-1) i) (r.mass (j-1) i) := Bound.self (r.cJets _ _)
  have h := a.add ((Bound.self (continuousOn_const (s := time) (c := (1:ℝ)))).mul
    (r.positive (j-1) i))
  simp only [mul_one] at h
  exact h.more (by unfold overhead; exact le_of_eq (by ring))

def reals (j i : ℕ) : Wave := fun t => |r.E j i t| + |r.F j i t|

theorem real_bound (j i) : Bound (r.reals j i) (2*(r.level j i).real) :=
  (Bound.self (r.loopE j i).base).abs.add (Bound.self (r.loopF j i).base).abs

structure Rows (C : ℝ) (j i : ℕ) : Prop where
  full : ∀ t ∈ time, r.jets j i t ≤ C*(r.lower j i t+r.measure j i t+r.reals j i t)
  shear : ∀ t ∈ time, r.a i^2*r.measure j i t ≤ C*r.lower j i t
  trace : ∀ t ∈ time, r.k i^2*|r.E j i t| ≤ C*r.lower j i t
  linear : ∃ u : ℝ, ∀ t ∈ time, |r.k i*r.F j i t + u*r.E j i t| ≤
    C*(r.lower j i t + r.k i*r.σ i*r.jets j i t)
  first : ∀ t ∈ time, |deriv (r.E j i) t - r.F j i t| ≤
    C*(r.lower j i t+r.σ i*r.jets j i t)

structure MoreRows (C ε : ℝ) (j i : ℕ) : Prop where
  second : ∀ t ∈ time, |deriv (r.F j i) t| ≤
    C*r.lower j i t + ε*(r.jets j i t + r.σ i*r.k i*|r.E (j+1) i t|)
  lift : ∀ t ∈ time, r.measure j i t ≤
    C*(r.lower j i t + r.reals j i t + r.a i^2*r.jets (j+1) i t) + ε*r.jets j i t

def charge (C : ℝ) := 16*C*overhead

theorem charge_pos {C : ℝ} (h : 0 < C) : 0 < charge C := by
  have a := zero_lt_one.trans_le one_le_overhead
  unfold charge
  positivity

end Run
end
end QS.CoreZero.Orbit
