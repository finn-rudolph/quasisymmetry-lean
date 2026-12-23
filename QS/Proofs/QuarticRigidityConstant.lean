module

public import QS.Proofs.QuarticRigidityLine
public import QS.Proofs.QuarticRigidityPole
public import QS.Proofs.QuarticRigidityCircle
import QS.Lib.PressureRowModelVars
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Constant curvature at P5. The zero-T and constant-norm exclusions
use the undivided rows of Bounded and Circle. -/

public section

namespace QS.Quartic.FixedK

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

open PressureRowModel
open scoped ContDiff

/-- The pole argument. A pole of x² + T² on an algebraic branch would violate the balances at
finite x or at infinity, including the bounded-T face of the undivided Q₃ and Q₄ at infinity. -/
theorem no_norm_motion (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0)
    (hT : ∀ l ∈ J, d.Yc l ≠ 0)
    (ha : ∃ p : Face.Bi, p ≠ 0 ∧ ∀ l ∈ J, Face.atPoint (d.x l) (d.Yc l) p = 0)
    (hm : ∀ l ∈ J, deriv (fun t => d.x t ^ 2 + d.Yc t ^ 2) l ≠ 0) : False :=
  h.pole_obstruction h.bounded_rows hx hT ha hm

theorem constant_norm (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0)
    (hT : ∀ l ∈ J, d.Yc l ≠ 0) :
    ∃ H : ℝ, ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H := by
  let f := fun t => d.x t ^ 2 + d.Yc t ^ 2
  have hf : ContDiffOn ℝ ∞ f J :=
    ((contDiffOn_x h.regular).pow 2).add ((contDiffOn_Yc h.regular).pow 2)
  obtain ⟨l, hl⟩ := h.nonempty
  refine ⟨f l, fun t ht => h.regular.isOpen.is_const_of_deriv_eq_zero h.connected
    (hf.differentiableOn (by simp)) ?_ ht hl⟩
  intro t ht
  by_contra hn
  obtain ⟨U, hu, h', hm⟩ := h.ball ht (contDiffOn_iterate_deriv h.regular.isOpen hf 1).continuousOn hn
  exact h'.no_norm_motion (fun s hs => hx s (hu hs)) (fun s hs => hT s (hu hs)) h'.algebraic hm

theorem rigidity (h : FixedK d J k) : d.ConstantOn J := by
  by_contra hm
  obtain ⟨U, hu, hx, ht | ht⟩ := h.subarc hm
  · exact hu.exclude_zero_T hx ht
  · obtain ⟨_, he⟩ := hu.constant_norm hx ht
    exact hu.exclude_norm hx he

end QS.Quartic.FixedK
