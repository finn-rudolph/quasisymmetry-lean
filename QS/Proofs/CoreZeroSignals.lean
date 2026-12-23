module

public import QS.Proofs.CoreZeroPoint
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounded scalar signals on successive angular periods, modulo uniformly vanishing errors. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open Set Filter Topology Asymptotics

noncomputable section


abbrev Index := ℕ × ℝ
abbrev Signal := Index → ℝ
def times := Icc (0 : ℝ) period
def sweep : Filter Index := atTop ×ˢ 𝓟 times
def Bound (f : Signal) : Prop := f =O[sweep] (1 : Signal)
def Small (f : Signal) : Prop := Tendsto f sweep (𝓝 0)

theorem whole_period {p : Index → Prop} :
    (∀ᶠ v in sweep, p v) ↔ ∀ᶠ n in atTop, ∀ t ∈ times, p (n,t) := by
  simp only [sweep, eventually_prod_principal_iff]

variable {f g : Signal}

theorem Bound.event (h : Bound f) : ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ t ∈ times, |f (n,t)| ≤ C := by
  obtain ⟨C,hc,hd⟩ := (show f =O[sweep] (1 : Signal) from h).exists_pos
  refine ⟨C,hc,(whole_period (p := fun v => |f v| ≤ C)).mp ?_⟩
  filter_upwards [hd.bound] with v hv
  simpa [Real.norm_eq_abs] using hv

theorem Small.event (h : Small f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ times, |f (n,t)| ≤ ε := by
  apply (whole_period (p := fun v => |f v| ≤ ε)).mp
  have l : Tendsto f sweep (𝓝 0) := h
  filter_upwards [l.norm.eventually (gt_mem_nhds (by simpa using he : ‖(0:ℝ)‖ < ε))] with v hv
  exact le_of_lt (by simpa [Real.norm_eq_abs] using hv)

theorem small_of_event (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ times, |f (n,t)| ≤ ε) :
    Small f := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  apply whole_period.mpr
  filter_upwards [h _ (half_pos he)] with n hn t ht
  simpa [Real.norm_eq_abs] using (hn _ ht).trans_lt (half_lt_self he)

theorem Bound.mul (h : Bound f) (k : Bound g) : Bound (f*g) := by
  unfold Bound at *
  simpa only [Pi.one_apply,one_mul] using! h.mul k

theorem Small.mul (h : Small f) (k : Bound g) : Small (f*g) := by
  have a : f =o[sweep] (1 : Signal) := (isLittleO_one_iff ℝ).mpr h
  unfold Bound at k
  apply (isLittleO_one_iff ℝ).mp
  simpa only [Pi.one_apply,one_mul] using! a.mul_isBigO k

def signals : Subring Signal where
  carrier := {f | Bound f}
  zero_mem' := isBigO_zero _ _
  one_mem' := isBigO_refl _ _
  add_mem' := fun h k => IsBigO.add h k
  mul_mem' := fun h k => Bound.mul h k
  neg_mem' := fun h => IsBigO.neg_left h

def errors : Ideal signals where
  carrier := {f | Small f.val}
  zero_mem' := tendsto_const_nhds
  add_mem' := by
    intro a b ha hb
    have h := Tendsto.add (show Tendsto a.val sweep (𝓝 0) from ha)
      (show Tendsto b.val sweep (𝓝 0) from hb)
    rw [add_zero] at h
    exact h
  smul_mem' := by
    intro a b hb
    rw [smul_eq_mul,mul_comm]
    exact Small.mul hb a.property

abbrev Q := signals ⧸ errors

def cl := Ideal.Quotient.mk errors

theorem cl_zero (a : signals) : cl a = 0 ↔ Small a.val :=
  Ideal.Quotient.eq_zero_iff_mem

theorem cl_eq (a b : signals) : cl a = cl b ↔ Small (a.val - b.val) := by
  rw [← sub_eq_zero,← map_sub,cl_zero]
  rfl

def Start (a : Q) : Prop := ∃ f : signals, cl f = a ∧
  Tendsto (fun n => f.val (n,0)) atTop (𝓝 0)

/-- Derivative in the time variable, including periodicity of the primitive. -/
def Diff (a b : Q) : Prop := ∃ f g : signals, cl f = a ∧ cl g = b ∧
  ∀ᶠ n in atTop, f.val (n,period) = f.val (n,0) ∧
    ∀ t ∈ times, HasDerivAt (fun u => f.val (n,u)) (g.val (n,t)) t

end

end QS.CoreZero.Cylinder
