module

public import QS.Proofs.TransverseKernelRigidityWitnessArc
import QS.Lib.RankRowsJet4
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The first two triangular solves on the moving arc of `TransverseKernelRigidity`.
We compare homogeneous parts coefficient by coefficient. All coefficients
are functions of arclength, so D differentiates the results of earlier solves.

Write s for the tilt, r for 1/K. In the order (normal, binormal, tangent)
the quadratic increment is

    (-x², xz - 3sx²/2, 0).

The cubic increment is

    ((1 - r³/3)x³ + rxz², r³x²z - rz³/3 + sx³/3, srx³/6 - rx²z/2).

In each binormal entry the pure x power is fixed last by the z column.
The lemmas `shape_two` and `shape_three` identify the resulting sums
with the disk recurrence before we evaluate the other columns. -/

namespace QS.TransverseKernelRigidityWitness

open Pressure RankOne RankDisk RankRows

noncomputable section

/-- A single term in the moving variables x,z. -/
private def term (i j : ℕ) (f : ℝ → ℝ) : Poly := axial f * (u ^ i * v ^ j)

private theorem cf_term (i j : ℕ) (f : ℝ → ℝ) (a b : ℕ) :
    coeff (term i j f) a b = if i = a ∧ j = b then f else 0 := by
  rw [term, u, v, axial, coeff, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one,
    coeff_monomial_mul]
  simp [fin2_ext_iff]

private def AtDegree (m : ℕ) (P : Poly) : Prop :=
  ∀ i j, i + j ≠ m → coeff P i j = 0

private theorem at_term {i j m : ℕ} (f : ℝ → ℝ) (h : i + j = m) :
    AtDegree m (term i j f) := by
  intro a b hn
  rw [cf_term, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact hn h

private theorem AtDegree.add {m : ℕ} {P Q : Poly} (h : AtDegree m P) (k : AtDegree m Q) :
    AtDegree m (P + Q) := by
  intro i j hn
  rw [cf_add, h i j hn, k i j hn, add_zero]

private theorem AtDegree.neg {m : ℕ} {P : Poly} (h : AtDegree m P) :
    AtDegree m (-P) := by
  intro i j hn
  rw [cf_neg, h i j hn, neg_zero]

private theorem at_scaled (m : ℕ) (c : ℝ) (P : Poly) :
    AtDegree m (scalar c * degreePart P m) := by
  intro i j hn
  rw [scalar, axial, coeff, MvPolynomial.coeff_C_mul]
  change _ * coeff (degreePart P m) i j = 0
  rw [cf_degreePart, ite_eq_right hn, mul_zero]

private theorem at_integral (m : ℕ) (P : Poly) :
    AtDegree (m + 1) (integralV (degreePart P m)) := by
  intro i j hn
  cases j with
  | zero => exact cf_integralV_zero _ _
  | succ j =>
    rw [cf_integralV_succ, cf_degreePart, ite_eq_right (by omega)]
    funext l
    simp

private theorem homogeneous_ext {P Q : Poly} {m : ℕ}
    (hP : AtDegree m P) (hQ : AtDegree m Q)
    (he : ∀ i j, i + j = m → ∀ l, coeff P i j l = coeff Q i j l) : P = Q := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [finsupp_fin2 e]
  by_cases h : e 0 + e 1 = m
  · exact funext (he _ _ h)
  · exact (hP _ _ h).trans (hQ _ _ h).symm

private theorem quadratic {P Q : Poly} (hP : AtDegree 2 P) (hQ : AtDegree 2 Q)
    (h20 : ∀ l, coeff P 2 0 l = coeff Q 2 0 l)
    (h11 : ∀ l, coeff P 1 1 l = coeff Q 1 1 l)
    (h02 : ∀ l, coeff P 0 2 l = coeff Q 0 2 l) : P = Q := by
  apply homogeneous_ext hP hQ
  intro i j h
  have : i = 2 ∧ j = 0 ∨ i = 1 ∧ j = 1 ∨ i = 0 ∧ j = 2 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h20
  · exact h11
  · exact h02

private theorem cubic {P Q : Poly} (hP : AtDegree 3 P) (hQ : AtDegree 3 Q)
    (h30 : ∀ l, coeff P 3 0 l = coeff Q 3 0 l)
    (h21 : ∀ l, coeff P 2 1 l = coeff Q 2 1 l)
    (h12 : ∀ l, coeff P 1 2 l = coeff Q 1 2 l)
    (h03 : ∀ l, coeff P 0 3 l = coeff Q 0 3 l) : P = Q := by
  apply homogeneous_ext hP hQ
  intro i j h
  have : i = 3 ∧ j = 0 ∨ i = 2 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 0 ∧ j = 3 := by omega
  rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h30
  · exact h21
  · exact h12
  · exact h03

private theorem cf_integral (P : Poly) (i j : ℕ) :
    coeff (integralV P) i j =
      if j = 0 then 0 else fun l => coeff P i (j - 1) l / j := by
  cases j with
  | zero => simp [cf_integralV_zero]
  | succ j => simp [cf_integralV_succ]

private theorem invF_eq : Data.invF =
    1 + scalar (-2) * u + scalar 3 * u ^ 2 + scalar (-4) * u ^ 3 + scalar 5 * u ^ 4 := by
  have h1 : scalar 1 = 1 := MvPolynomial.C_1
  norm_num [Data.invF, Finset.sum_range_succ, h1]

private theorem deriv_s (l : ℝ) : deriv arc.s l = r l ^ 2 - arc.s l ^ 2 := (hasTilt l).deriv

private theorem deriv_neg_one : deriv (-1 : ℝ → ℝ) = 0 := by
  funext x
  exact deriv_const x (-1)

-- The cubic velocity uses the two partial derivatives of H through degree three.
attribute [local simp] cf_mul_00 cf_mul_10 cf_mul_01 cf_mul_20 cf_mul_11 cf_mul_02
  cf_mul_30 cf_mul_21 cf_mul_12 cf_mul_03 cf_mul_40 cf_mul_31 cf_mul_22 cf_mul_13 cf_mul_04
  cf_add cf_sub cf_neg cf_pow_two cf_pow_three cf_pow_four cf_zero cf_one cf_axial cf_scalar
  cf_term cf_u cf_v cf_du cf_dv cf_D cf_degreePart cf_integral
  deriv_one_fun deriv_zero_fun deriv_neg_one deriv_s
  Data.E₁ Data.E₂ Data.metric Data.velocity Data.advect Xu Xv Data.normResidual Data.areaResidual
  det potential invF_eq longitudinal lambda log_deriv torsion

private def linear : Triple := ⟨u, v, 0⟩

/-- The linear velocity has only a tangent component through degree one. -/
private theorem tangent_two :
    scalar (1 / (2 : ℕ)) * degreePart (u * arc.E₁ linear + v * arc.E₂ linear) 2 = 0 := by
  refine quadratic (at_scaled _ _ _) (fun i j _ => cf_zero i j) ?_ ?_ ?_
  all_goals
    intro l
    simp [linear, r, -mul_eq_zero, -div_eq_zero_iff]
    field_simp [(K_pos l).ne']
    ring

private theorem normal_two :
    scalar (1 / 2) * degreePart (arc.normResidual linear) 2 = term 2 0 (-1) := by
  refine quadratic (at_scaled _ _ _) (at_term _ rfl) ?_ ?_ ?_
  all_goals
    intro l
    simp [linear, r]
    field_simp [(K_pos l).ne']
    ring

private def n₂ : Poly := u + term 2 0 (-1)

private theorem area_two :
    integralV (degreePart (arc.areaResidual ⟨n₂, v, 0⟩) 1) = term 1 1 (-1) := by
  refine quadratic (at_integral 1 _) (at_term _ rfl) ?_ ?_ ?_
  all_goals
    intro l
    simp [n₂, r]
  norm_num

private def b₂ : Poly := v - term 1 1 (-1)
private def before₂ : Triple := ⟨n₂, b₂, 0⟩

private theorem triangular_two : arc.triangular 2 linear = before₂ := by
  simp only [Data.triangular, tangent_two, sub_zero]
  change (let n := scalar (1 / 2) * degreePart (arc.normResidual linear) 2
          let Z : Triple := ⟨u + n, v, 0⟩
          (⟨Z.N, Z.L - integralV (degreePart (arc.areaResidual Z) 1), Z.T⟩ : Triple)) = _
  rw [normal_two]
  change (⟨n₂, v - integralV (degreePart (arc.areaResidual ⟨n₂, v, 0⟩) 1), 0⟩ : Triple) = _
  rw [area_two]
  rfl

private def f₂ (l : ℝ) : ℝ := -3 * arc.s l / 2

private theorem deriv_f₂ (l : ℝ) :
    deriv f₂ l = -3 * (r l ^ 2 - arc.s l ^ 2) / 2 :=
  (((hasTilt l).const_mul (-3)).div_const 2).deriv

private theorem pivot_two : arc.selectFree 2 before₂ = f₂ := by
  funext l
  simp [Data.selectFree, show arc.c.b = 1 from rfl, Data.residual, before₂, n₂, b₂,
    f₂, r]
  field_simp [(K_pos l).ne']
  ring

private def solved₂ : Triple := ⟨n₂, b₂ + term 2 0 f₂, 0⟩

private theorem shape_two : arc.shape 2 = solved₂ := by
  change Data.addFree 2 (arc.triangular 2 linear)
    (arc.selectFree 2 (arc.triangular 2 linear)) = _
  rw [triangular_two, pivot_two]
  simp only [Data.addFree, before₂, solved₂, term, pow_zero, mul_one]

public theorem row20 (l : ℝ) : arc.row 2 0 l = 0 := by
  rw [Data.row, shape_two]
  simp [Data.residual, solved₂, n₂, b₂, deriv_f₂, r, -mul_eq_zero]
  unfold f₂
  field_simp [(K_pos l).ne']
  ring

/-! At degree three the earlier pivot depends on arclength, so the
tangent solve already uses its derivative. We record the actual
displacement increments (the tangent and area solves subtract). -/

private def t30 (l : ℝ) : ℝ := arc.s l * r l / 6
private def t21 (l : ℝ) : ℝ := -r l / 2
private def t₃ : Poly := term 3 0 t30 + term 2 1 t21

private theorem tangent_three :
    scalar (1 / (3 : ℕ)) * degreePart (u * arc.E₁ solved₂ + v * arc.E₂ solved₂) 3 =
      -t₃ := by
  refine cubic (at_scaled _ _ _)
    (by apply AtDegree.neg; apply AtDegree.add <;> exact at_term _ rfl) ?_ ?_ ?_ ?_
  all_goals
    intro l
    simp [solved₂, n₂, b₂, t₃, t30, t21, deriv_f₂, f₂, r, -mul_eq_zero, -div_eq_zero_iff]
  all_goals
    field_simp [(K_pos l).ne']
    ring

private theorem deriv_t30 (l : ℝ) :
    deriv t30 l = ((r l ^ 2 - arc.s l ^ 2) * r l + arc.s l * (-2 * arc.s l * r l)) / 6 :=
  (((hasTilt l).mul (hasReciprocal l)).div_const 6).deriv

private theorem deriv_t21 (l : ℝ) : deriv t21 l = -(-2 * arc.s l * r l) / 2 :=
  ((hasReciprocal l).neg.div_const 2).deriv

private def n30 (l : ℝ) : ℝ := 1 - r l ^ 3 / 3
private def n₃ : Poly := term 3 0 n30 + term 1 2 r
private def withTangent : Triple := ⟨n₂, solved₂.L, t₃⟩

private theorem normal_three :
    scalar (1 / 2) * degreePart (arc.normResidual withTangent) 3 = n₃ := by
  refine cubic (at_scaled _ _ _) (by apply AtDegree.add <;> exact at_term _ rfl) ?_ ?_ ?_ ?_
  all_goals
    intro l
    simp [withTangent, solved₂, n₂, b₂, t₃, n₃, deriv_t30, deriv_t21, deriv_f₂,
      t30, t21, n30, f₂, r, -mul_eq_zero, -div_eq_zero_iff]
  all_goals
    field_simp [(K_pos l).ne']
    ring

private def b21 (l : ℝ) : ℝ := r l ^ 3
private def b03 (l : ℝ) : ℝ := -r l / 3
private def b₃ : Poly := term 2 1 b21 + term 0 3 b03
private def withNormal : Triple := ⟨n₂ + n₃, solved₂.L, t₃⟩

private theorem area_three :
    integralV (degreePart (arc.areaResidual withNormal) 2) = -b₃ := by
  refine cubic (at_integral 2 _)
    (by apply AtDegree.neg; apply AtDegree.add <;> exact at_term _ rfl) ?_ ?_ ?_ ?_
  all_goals
    intro l
    simp [withNormal, solved₂, n₂, b₂, t₃, n₃, b₃,
      n30, b21, b03, r, -mul_eq_zero, -div_eq_zero_iff]
  all_goals
    field_simp [(K_pos l).ne']
  ring

private def before₃ : Triple := ⟨n₂ + n₃, solved₂.L + b₃, t₃⟩

private theorem triangular_three : arc.triangular 3 solved₂ = before₃ := by
  simp only [Data.triangular, tangent_three, sub_neg_eq_add]
  rw [show solved₂.T = 0 from rfl, zero_add]
  change (let n := scalar (1 / 2) * degreePart (arc.normResidual withTangent) 3
          let Z : Triple := ⟨n₂ + n, solved₂.L, t₃⟩
          (⟨Z.N, Z.L - integralV (degreePart (arc.areaResidual Z) 2), Z.T⟩ : Triple)) = _
  rw [normal_three]
  change (⟨n₂ + n₃, solved₂.L - integralV (degreePart (arc.areaResidual withNormal) 2),
    t₃⟩ : Triple) = _
  rw [area_three, sub_neg_eq_add]
  rfl

private theorem deriv_r (l : ℝ) : deriv r l = -2 * arc.s l * r l := (hasReciprocal l).deriv

private theorem deriv_b21 (l : ℝ) :
    deriv b21 l = 3 * r l ^ 2 * (-2 * arc.s l * r l) := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using! ((hasReciprocal l).pow 3).deriv

private theorem deriv_b03 (l : ℝ) : deriv b03 l = -(-2 * arc.s l * r l) / 3 :=
  ((hasReciprocal l).neg.div_const 3).deriv

private theorem deriv_n30 (l : ℝ) :
    deriv n30 l = -(3 * r l ^ 2 * (-2 * arc.s l * r l) / 3) := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub] using!
    ((((hasReciprocal l).pow 3).div_const 3).const_sub 1).deriv

private def f₃ (l : ℝ) : ℝ := arc.s l / 3

private theorem deriv_f₃ (l : ℝ) : deriv f₃ l = (r l ^ 2 - arc.s l ^ 2) / 3 :=
  ((hasTilt l).div_const 3).deriv

attribute [local simp] Data.residual before₃ solved₂ n₂ b₂ t₃ n₃ b₃ deriv_t30 deriv_t21
  deriv_f₂ deriv_r deriv_n30 deriv_b21 deriv_b03 deriv_f₃ t30 t21 n30 b21 b03 f₂ f₃ r

private theorem pivot_three : arc.selectFree 3 before₃ = f₃ := by
  funext l
  simp [Data.selectFree, show arc.c.b = 1 from rfl, -mul_eq_zero, -div_eq_zero_iff]
  field_simp [(K_pos l).ne']
  ring

private def solved₃ : Triple := ⟨n₂ + n₃, solved₂.L + b₃ + term 3 0 f₃, t₃⟩

private theorem shape_three : arc.shape 3 = solved₃ := by
  rw [Data.shape, shape_two, triangular_three, pivot_three]
  simp only [Data.addFree, before₃, solved₃, term, pow_zero, mul_one]

public theorem row32 (l : ℝ) : arc.row 3 2 l = 0 := by
  rw [Data.row, shape_three]
  simp [solved₃, -mul_eq_zero, -div_eq_zero_iff]
  field_simp [(K_pos l).ne']
  ring

public theorem row30 (l : ℝ) : arc.row 3 0 l = 2 / arc.K l := by
  rw [Data.row, shape_three]
  simp [solved₃]
  field_simp [(K_pos l).ne']
  ring

/-- The lower two equations and the tilt law hold, yet R₃₀ fails everywhere. -/
public theorem row30_pos (l : ℝ) : 0 < arc.row 3 0 l := by
  rw [row30]
  exact div_pos zero_lt_two (K_pos l)

end

end QS.TransverseKernelRigidityWitness
