module

public import QS.Proofs.CoreZeroSignals
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Product rules and initial conditions for periodic limits. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section

variable {a b c d : Q}

theorem times_left : (0 : ℝ) ∈ times := ⟨le_rfl,period_pos.le⟩
theorem times_right : period ∈ times := ⟨period_pos.le,le_rfl⟩

theorem Start.add (h : Start a) (k : Start b) : Start (a+b) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := k
  exact ⟨f+g,map_add _ _ _,by simpa only [zero_add] using! hf.add hg⟩

theorem Start.sub (h : Start a) (k : Start b) : Start (a-b) := by
  obtain ⟨f,rfl,hf⟩ := h
  obtain ⟨g,rfl,hg⟩ := k
  exact ⟨f-g,map_sub _ _ _,by simpa only [sub_self] using! hf.sub hg⟩

theorem Start.sq (h : Start a) : Start (a*a) := by
  obtain ⟨f,rfl,hf⟩ := h
  exact ⟨f*f,map_mul _ _ _,by simpa only [zero_mul] using! hf.mul hf⟩

theorem Diff.zero : Diff 0 0 := by
  refine ⟨0,0,map_zero _,map_zero _,Eventually.of_forall fun n => ⟨rfl,fun t _ => ?_⟩⟩
  exact hasDerivAt_const _ _

theorem Diff.add (h : Diff a b) (k : Diff c d) : Diff (a+c) (b+d) := by
  obtain ⟨f,g,rfl,rfl,hf⟩ := h
  obtain ⟨u,v,rfl,rfl,hu⟩ := k
  refine ⟨f+u,g+v,map_add _ _ _,map_add _ _ _,?_⟩
  filter_upwards [hf,hu] with n hn hm
  refine ⟨?_,fun t ht => (hn.2 t ht).add (hm.2 t ht)⟩
  change f.val _ + u.val _ = f.val _ + u.val _
  rw [hn.1,hm.1]

theorem Diff.sub (h : Diff a b) (k : Diff c d) : Diff (a-c) (b-d) := by
  obtain ⟨f,g,rfl,rfl,hf⟩ := h
  obtain ⟨u,v,rfl,rfl,hu⟩ := k
  refine ⟨f-u,g-v,map_sub _ _ _,map_sub _ _ _,?_⟩
  filter_upwards [hf,hu] with n hn hm
  refine ⟨?_,fun t ht => (hn.2 t ht).sub (hm.2 t ht)⟩
  change f.val _ - u.val _ = f.val _ - u.val _
  rw [hn.1,hm.1]

theorem Diff.mul (h : Diff a b) (k : Diff c d) : Diff (a*c) (b*c+a*d) := by
  obtain ⟨f,g,rfl,rfl,hf⟩ := h
  obtain ⟨u,v,rfl,rfl,hu⟩ := k
  refine ⟨f*u,g*u+f*v,map_mul _ _ _,by rw [map_add,map_mul,map_mul],?_⟩
  filter_upwards [hf,hu] with n hn hm
  refine ⟨?_,fun t ht => (hn.2 t ht).mul (hm.2 t ht)⟩
  change f.val _ * u.val _ = f.val _ * u.val _
  rw [hn.1,hm.1]

theorem Diff.neg (h : Diff a b) : Diff (-a) (-b) := by simpa using Diff.zero.sub h

theorem Diff.sq (h : Diff a b) : Diff (a*a) (2*a*b) := by
  convert h.mul h using 1
  ring

theorem no_squares (h : a*a+b*b=0) : a=0 ∧ b=0 := by
  obtain ⟨f,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨g,rfl⟩ := Ideal.Quotient.mk_surjective b
  change cl f * cl f + cl g * cl g = 0 at h
  rw [← map_mul,← map_mul,← map_add,cl_zero] at h
  change cl f = 0 ∧ cl g = 0
  rw [cl_zero,cl_zero]
  constructor
  · apply small_of_event
    intro ε he
    filter_upwards [h.event (pow_pos he 2)] with n hn t ht
    have k : |f.val (n,t) * f.val (n,t) + g.val (n,t) * g.val (n,t)| ≤ ε^2 := hn t ht
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [le_abs_self (f.val (n,t) * f.val (n,t) + g.val (n,t) * g.val (n,t)),sq_nonneg (g.val (n,t))]) he.le
  · apply small_of_event
    intro ε he
    filter_upwards [h.event (pow_pos he 2)] with n hn t ht
    have k : |f.val (n,t) * f.val (n,t) + g.val (n,t) * g.val (n,t)| ≤ ε^2 := hn t ht
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [le_abs_self (f.val (n,t) * f.val (n,t) + g.val (n,t) * g.val (n,t)),sq_nonneg (f.val (n,t))]) he.le

end

end QS.CoreZero.Cylinder
