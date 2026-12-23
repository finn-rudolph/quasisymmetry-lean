module

public import QS.Lib.RankDiskJet
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases

/-! Two algebraic consequences inside `HasRows`.

* The pure `xᵐ` binormal coefficient of `shape 4` is the selected one, `selectFree m (before m)`,
  for `2 ≤ m ≤ 4`: later degrees never change it. So `Reconstructed.binormal` alone gives
  `f m = selectFree m (before m)` (the `transverse` field), in both orientations.
* For `b = 0` the column `i = 0` of the free change gives `row m 0 = initial m 0 + m K f'`, so
  the vanishing rows give the `L` law `f' = -initial m 0 / (m K)` (the `binormal` field). -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

variable (d : Data)

theorem coeff_shape_L_succ {k : ℕ} (hk : 1 ≤ k) {m : ℕ} (hm : m ≤ k) :
    (d.shape (k + 1)).L.coeff (Finsupp.single 0 m) = (d.shape k).L.coeff (Finsupp.single 0 m) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨PL, hL⟩ := (triangular_L d) (j + 2) (d.shape (j + 1))
  show (Data.addFree (j + 2) (d.triangular (j + 2) (d.shape (j + 1))) _).L.coeff _ = _
  rw [addFree_L, MvPolynomial.coeff_add, hL, MvPolynomial.coeff_sub, coeff_free, if_neg]
  · have hI : HighOrder (j + 1 + 1) (integralV (degreePart PL (j + 2 - 1))) := by
      have := highOrder_integralV (highOrder_degreePart PL (j + 2 - 1))
      rwa [show j + 2 - 1 + 1 = j + 1 + 1 by omega] at this
    rw [hI _ (by rw [Finsupp.degree_single]; omega)]
    simp
  · intro h
    have := congrArg (fun g : Fin 2 →₀ ℕ => g 0) h
    simp at this
    omega

theorem coeff_shape_L_self {m : ℕ} (hm : 2 ≤ m) :
    (d.shape m).L.coeff (Finsupp.single 0 m) = d.selectFree m (d.before m) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  show (Data.addFree (j + 2) (d.before (j + 2)) (d.selectFree (j + 2) (d.before (j + 2)))).L.coeff
    _ = _
  rw [addFree_L, MvPolynomial.coeff_add, before_L_coeff d hm, coeff_free, if_pos rfl, zero_add]

/-- The pure `xᵐ` binormal coefficient of `shape 4` is the selected one. -/
theorem coeff_shape_four_L {m : ℕ} (h2 : 2 ≤ m) (h4 : m ≤ 4) :
    coeff (d.shape 4).L m 0 = d.selectFree m (d.before m) := by
  have e : coeff (d.shape 4).L m 0 = (d.shape 4).L.coeff (Finsupp.single 0 m) := by
    simp [coeff]
  rw [e]
  interval_cases m
  · rw [coeff_shape_L_succ d (k := 3) (by norm_num) (by norm_num),
      coeff_shape_L_succ d (k := 2) (by norm_num) (by norm_num), coeff_shape_L_self d le_rfl]
  · rw [coeff_shape_L_succ d (k := 3) (by norm_num) (by norm_num),
      coeff_shape_L_self d (by norm_num)]
  · exact coeff_shape_L_self d (by norm_num)

theorem selectFree_of_b (hb : d.c.b = 0) (m : ℕ) (U : Triple) : d.selectFree m U = d.f m := by
  funext l
  simp [Data.selectFree, hb]

theorem shape_eq_addFree {m : ℕ} (hm : 2 ≤ m) :
    d.shape m = Data.addFree m (d.before m) (d.selectFree m (d.before m)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  rfl

theorem cf_mul_v_zero (P : Poly) (i : ℕ) : coeff (P * v) i 0 = 0 := by
  classical
  rw [coeff, v, MvPolynomial.coeff_mul_X']
  simp

/-- The column `i = 0` of the free change for `b = 0`. -/
theorem row_zero_of_b (hb : d.c.b = 0) {m : ℕ} (hm : 2 ≤ m) (l : ℝ) :
    d.row m 0 l = d.initial m 0 l + (m : ℝ) * d.K l * deriv (d.f m) l := by
  have h := change_coeff (d := d) hm (d.f m) (i := 0) (by omega) l
  have e1 : d.row m 0 l =
      coeff (d.residual (Data.addFree m (d.before m) (d.f m)) m) (m - 1 - 0) 0 l := by
    rw [Data.row, shape_eq_addFree d hm, selectFree_of_b d hb]
  rw [e1, h]
  congr 1
  rw [increment_eq, hb, cf_sub, Pi.sub_apply, cf_mul_v_zero, Pi.zero_apply, sub_zero]
  have e3 : scalar (m : ℝ) * axial d.K * (axial (deriv (d.f m)) + (scalar (m : ℝ) + 1) *
      scalar 0 * axial d.s * axial (d.f m)) =
      axial (fun l => (m : ℝ) * d.K l * deriv (d.f m) l) := by
    have h0 : scalar 0 = 0 := by rw [scalar, axial, const_zero_fun, map_zero]
    rw [h0, mul_zero, zero_mul, zero_mul, add_zero]
    simp only [scalar, axial, ← map_mul]
    rfl
  rw [e3, show m - 1 - 0 = m - 1 by omega]
  simp only [Pressure.coeff]
  rw [coeff_free, if_pos (by simp)]

end

end QS.RankDisk
