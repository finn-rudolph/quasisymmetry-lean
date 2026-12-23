module

public import QS.Lib.ActiveClockFieldRemoval
import QS.Lib.PressureInputTable
import QS.Lib.PressureRowModel
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Coefficientwise Taylor congruence

This relation permits replacement of a smooth input by another input with
the same entire series at one center. In particular it does not require an
equation flat at the center to hold as an equation of smooth germs.
-/

@[expose] public section

namespace QS.ActiveClock

open Pressure TaylorField
open scoped ContDiff

variable {s : ℝ} {f g f' g' : ℝ → ℝ} {p q p' q' : Poly}

structure SameJet (s : ℝ) (f g : ℝ → ℝ) : Prop where
  left : ContDiffAt ℝ ∞ f s
  right : ContDiffAt ℝ ∞ g s
  eq : taylorAt f s = taylorAt g s

namespace SameJet

theorem of_smooth (hf : ContDiffAt ℝ ∞ f s) : SameJet s f f := ⟨hf, hf, rfl⟩

theorem const (c : ℝ) : SameJet s (fun _ => c) (fun _ => c) := of_smooth contDiffAt_const

theorem zero : SameJet s 0 0 := const 0

theorem add (h : SameJet s f g) (h' : SameJet s f' g') : SameJet s (f + f') (g + g') :=
  ⟨h.left.add h'.left, h.right.add h'.right, by
    rw [Pi.add_def, Pi.add_def, taylor_add h.left h'.left, taylor_add h.right h'.right, h.eq, h'.eq]⟩

theorem sub (h : SameJet s f g) (h' : SameJet s f' g') : SameJet s (f - f') (g - g') :=
  ⟨h.left.sub h'.left, h.right.sub h'.right, by
    rw [Pi.sub_def, Pi.sub_def, taylor_sub h.left h'.left, taylor_sub h.right h'.right, h.eq, h'.eq]⟩

theorem mul (h : SameJet s f g) (h' : SameJet s f' g') : SameJet s (f * f') (g * g') :=
  ⟨h.left.mul h'.left, h.right.mul h'.right, by
    rw [Pi.mul_def, Pi.mul_def, taylor_mul h.left h'.left, taylor_mul h.right h'.right, h.eq, h'.eq]⟩

theorem div_const (h : SameJet s f g) (c : ℝ) :
    SameJet s (fun l => f l / c) (fun l => g l / c) := by
  simp only [div_eq_mul_inv]
  exact h.mul (const _)

theorem sum {ι : Type*} {t : Finset ι} {u v : ι → ℝ → ℝ}
    (h : ∀ i ∈ t, SameJet s (u i) (v i)) :
    SameJet s (∑ i ∈ t, u i) (∑ i ∈ t, v i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem diff (h : SameJet s f g) : SameJet s (deriv f) (deriv g) :=
  ⟨contDiffAt_deriv h.left, contDiffAt_deriv h.right, by rw [taylor_deriv, taylor_deriv, h.eq]⟩

theorem iterate (h : SameJet s f g) (n : ℕ) :
    SameJet s (deriv^[n] f) (deriv^[n] g) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ']; exact ih.diff

end SameJet

def SamePoly (s : ℝ) (p q : Poly) : Prop := ∀ e, SameJet s (p.coeff e) (q.coeff e)

namespace SamePoly

open MvPolynomial

theorem of_smooth (hp : p ∈ disk ⊤ s ⊤) : SamePoly s p p :=
  fun e => SameJet.of_smooth (hp e le_top).1

theorem zero : SamePoly s 0 0 := of_smooth (zero_mem _)
theorem one : SamePoly s 1 1 := of_smooth (one_mem _)

theorem add (h : SamePoly s p q) (h' : SamePoly s p' q') : SamePoly s (p + p') (q + q') :=
  fun e => (h e).add (h' e)

theorem sub (h : SamePoly s p q) (h' : SamePoly s p' q') : SamePoly s (p - p') (q - q') := by
  intro e
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub]
  exact (h e).sub (h' e)

theorem mul (h : SamePoly s p q) (h' : SamePoly s p' q') : SamePoly s (p * p') (q * q') := by
  intro e
  rw [coeff_mul, coeff_mul]
  exact SameJet.sum fun i _ => (h i.1).mul (h' i.2)

theorem axial_eq (h : SameJet s f g) : SamePoly s (axial f) (axial g) := by
  intro e
  rw [axial, axial, coeff_C, coeff_C]
  split
  · exact h
  · exact SameJet.zero

theorem part (h : SamePoly s p q) (m : ℕ) : SamePoly s (degreePart p m) (degreePart q m) := by
  intro e
  rw [degreePart, degreePart, coeff_homogeneousComponent, coeff_homogeneousComponent]
  split
  · exact h e
  · exact SameJet.zero

theorem partial_eq (h : SamePoly s p q) (i : Fin 2) : SamePoly s (pderiv i p) (pderiv i q) := by
  intro e
  rw [coeff_pderiv, coeff_pderiv]
  refine (h _).mul (SameJet.of_smooth ?_)
  exact ((germs (⊤ : Subalgebra ℂ (LaurentSeries ℂ)) s).add_mem
    (natCast_mem _ (e i)) (one_mem _)).1

theorem rotation (h : SamePoly s p q) : SamePoly s (R p) (R q) :=
  ((of_smooth disk_u).mul (h.partial_eq 1)).sub ((of_smooth disk_v).mul (h.partial_eq 0))

theorem axial_deriv (h : SamePoly s p q) : SamePoly s (D p) (D q) := by
  intro e
  obtain ⟨i, j, rfl⟩ : ∃ i j, PressureInput.key i j = e :=
    ⟨_, _, PressureInput.key_eq e⟩
  change SameJet s (Pressure.coeff (D p) i j) (Pressure.coeff (D q) i j)
  rw [PressureRowModel.coeff_D, PressureRowModel.coeff_D]
  exact (h _).diff

private theorem integral_succ (p : Poly) (i j : ℕ) :
    (integralV p).coeff (PressureInput.key i (j + 1)) =
      (fun l => p.coeff (PressureInput.key i j) l / ((j : ℝ) + 1)) :=
  funext fun l => PressureInput.coeff_integralV p l i j

theorem integral (h : SamePoly s p q) : SamePoly s (integralV p) (integralV q) := by
  intro e
  obtain ⟨i, j, rfl⟩ : ∃ i j, PressureInput.key i j = e :=
    ⟨_, _, PressureInput.key_eq e⟩
  cases j with
  | zero =>
    rw [PressureInput.coeff_integralV_zero, PressureInput.coeff_integralV_zero]
    exact SameJet.zero
  | succ j =>
    rw [integral_succ, integral_succ]
    exact (h _).div_const _

end SamePoly

end QS.ActiveClock
