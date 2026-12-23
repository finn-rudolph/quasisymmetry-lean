module

public import QS.Lib.ActiveClockFieldTaylor
import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Coefficients in a differential algebra through a specified disk degree.
A truncation is necessary because higher transported pairs may still be present. -/

@[expose] public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField
open scoped ContDiff

variable {E : Subalgebra ℂ ℂ⸨X⸩} {s : ℝ} {f : ℝ → ℝ}

theorem scalar_mem (E : Subalgebra ℂ ℂ⸨X⸩) (z : ℂ) : HahnSeries.C z ∈ E := by
  rw [← algebraMap_C]
  exact E.algebraMap_mem _

theorem div_scalar_mem {z : ℂ⸨X⸩} (hz : z ∈ E) (c : ℂ) : z / HahnSeries.C c ∈ E := by
  rw [div_eq_mul_inv, ← map_inv₀]
  exact E.mul_mem hz (scalar_mem E _)

noncomputable def germs (E : Subalgebra ℂ ℂ⸨X⸩) (s : ℝ) : Subring (ℝ → ℝ) where
  carrier := {f | ContDiffAt ℝ ∞ f s ∧ taylorAt f s ∈ E}
  zero_mem' := ⟨contDiffAt_const, by rw [Pi.zero_def, taylor_const]; exact scalar_mem E _⟩
  one_mem' := ⟨contDiffAt_const, by rw [Pi.one_def, taylor_const]; exact scalar_mem E _⟩
  add_mem' := fun {f g} hf hg => ⟨ContDiffAt.add hf.1 hg.1, by
    rw [Pi.add_def, taylor_add hf.1 hg.1]
    exact E.add_mem hf.2 hg.2⟩
  mul_mem' := fun {f g} hf hg => ⟨ContDiffAt.mul hf.1 hg.1, by
    rw [Pi.mul_def, taylor_mul hf.1 hg.1]
    exact E.mul_mem hf.2 hg.2⟩
  neg_mem' := fun {f} hf => ⟨ContDiffAt.neg hf.1, by
    rw [Pi.neg_def, taylor_real, taylorSeries_neg, map_neg, ← taylor_real]
    exact E.neg_mem hf.2⟩

theorem constant_mem (c : ℝ) : (fun _ : ℝ => c) ∈ germs E s :=
  ⟨contDiffAt_const, by rw [taylor_const]; exact scalar_mem _ _⟩

theorem deriv_mem (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hf : f ∈ germs E s) :
    deriv f ∈ germs E s :=
  ⟨contDiffAt_deriv hf.1, by rw [taylor_deriv]; exact hd _ hf.2⟩

theorem reciprocal_mem (hf : f ∈ germs E s) (h : f s ≠ 0) (hi : (taylorAt f s)⁻¹ ∈ E) :
    (fun l => (f l)⁻¹) ∈ germs E s :=
  ⟨hf.1.inv h, by rw [taylor_inv hf.1 h]; exact hi⟩

theorem div_const_mem (hf : f ∈ germs E s) (c : ℝ) :
    (fun l => f l / c) ∈ germs E s := by
  simp only [div_eq_mul_inv]
  exact mul_mem hf (constant_mem c⁻¹)

open MvPolynomial

noncomputable def disk (E : Subalgebra ℂ ℂ⸨X⸩) (s : ℝ) (b : WithTop ℕ) :
    Subring Poly where
  carrier := {p | ∀ e, ↑e.degree ≤ b → p.coeff e ∈ germs E s}
  zero_mem' := by intro e _; simp
  one_mem' := by intro e _; rw [coeff_one]; split <;> simp
  add_mem' := by
    intro p q hp hq e he
    change (p.coeff e + q.coeff e) ∈ germs E s
    exact add_mem (hp e he) (hq e he)
  neg_mem' := by
    intro p hp e he
    rw [MvPolynomial.coeff_neg]
    exact neg_mem (hp e he)
  mul_mem' := by
    intro p q hp hq e he
    rw [coeff_mul]
    apply sum_mem
    rintro ⟨i, j⟩ hij
    have h : i + j = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [← h, map_add] at he
    exact mul_mem (hp i ((WithTop.coe_le_coe.mpr (Nat.le_add_right _ _)).trans he))
      (hq j ((WithTop.coe_le_coe.mpr (Nat.le_add_left _ _)).trans he))

variable {p : Poly} {b c : WithTop ℕ} {m : ℕ}

theorem disk_mono (hp : p ∈ disk E s b) (hc : c ≤ b) : p ∈ disk E s c :=
  fun e he => hp e (he.trans hc)

theorem disk_all (hp : p ∈ disk E s ⊤) : p ∈ disk E s b := disk_mono hp le_top

theorem disk_coeff (hp : p ∈ disk E s ⊤) (i j : ℕ) :
    Pressure.coeff p i j ∈ germs E s := hp _ le_top

theorem disk_monomial (hf : f ∈ germs E s) (e : Fin 2 →₀ ℕ) :
    MvPolynomial.monomial e f ∈ disk E s b := by
  intro i _
  rw [coeff_monomial]
  split
  · exact hf
  · exact zero_mem _

theorem disk_axial (hf : f ∈ germs E s) : axial f ∈ disk E s b := disk_monomial hf 0

theorem disk_scalar (r : ℝ) : scalar r ∈ disk E s b := disk_axial (constant_mem r)

theorem disk_X (i : Fin 2) : (X i : Poly) ∈ disk E s b := disk_monomial (one_mem _) _

theorem disk_u : u ∈ disk E s b := disk_X _
theorem disk_v : v ∈ disk E s b := disk_X _
theorem disk_q : Pressure.q ∈ disk E s b :=
  add_mem (pow_mem disk_u 2) (pow_mem disk_v 2)

theorem disk_part (hp : p ∈ disk E s b) (hm : ↑m ≤ b) :
    degreePart p m ∈ disk E s ⊤ := by
  intro e _
  rw [degreePart, coeff_homogeneousComponent]
  split
  · rename_i h; exact hp e (h ▸ hm)
  · exact zero_mem _

theorem disk_through (hp : p ∈ disk E s ⊤) (m : ℕ) : through p m ∈ disk E s ⊤ :=
  sum_mem fun _ _ => disk_part hp le_top

theorem disk_pderiv (hp : p ∈ disk E s ⊤) (i : Fin 2) :
    pderiv i p ∈ disk E s ⊤ := by
  intro e _
  rw [coeff_pderiv]
  exact mul_mem (hp _ le_top) (add_mem (_root_.natCast_mem (germs E s) (e i)) (one_mem _))

theorem disk_R (hp : p ∈ disk E s ⊤) : R p ∈ disk E s ⊤ :=
  sub_mem (mul_mem disk_u (disk_pderiv hp 1)) (mul_mem disk_v (disk_pderiv hp 0))

theorem disk_D (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hp : p ∈ disk E s ⊤) :
    D p ∈ disk E s ⊤ :=
  sum_mem fun e _ => disk_monomial (deriv_mem hd (hp e le_top)) _

theorem disk_integral (hp : p ∈ disk E s ⊤) : integralV p ∈ disk E s ⊤ :=
  sum_mem fun e _ => disk_monomial (div_const_mem (hp e le_top) _) _

theorem disk_pderiv_low (hp : p ∈ disk E s ↑(m + 1)) (i : Fin 2) :
    pderiv i p ∈ disk E s ↑m := by
  intro e he
  rw [coeff_pderiv]
  refine mul_mem ?_ (add_mem (_root_.natCast_mem (germs E s) (e i)) (one_mem _))
  apply hp
  rw [map_add, Finsupp.degree_single]
  exact WithTop.coe_le_coe.mpr (Nat.succ_le_succ (WithTop.coe_le_coe.mp he))

theorem disk_X_mul (hp : p ∈ disk E s ↑m) (i : Fin 2) :
    X i * p ∈ disk E s ↑(m + 1) := by
  intro e he
  rw [coeff_X_mul']
  split
  · rename_i hi
    have h : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have hdeg := congrArg Finsupp.degree (tsub_add_cancel_of_le h)
    rw [map_add, Finsupp.degree_single] at hdeg
    exact hp _ (WithTop.coe_le_coe.mpr (Nat.le_of_succ_le_succ
      (hdeg.le.trans (WithTop.coe_le_coe.mp he))))
  · exact zero_mem _

end QS.ActiveClock
