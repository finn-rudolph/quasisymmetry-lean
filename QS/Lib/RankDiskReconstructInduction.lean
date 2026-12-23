module

public import QS.Lib.RankDiskReconstructStep
public import QS.Lib.RankDiskSelect
import QS.Lib.RankDiskSources
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The induction on the degree behind `RankDisk.reconstructed`, for arbitrary data.

Let `D` be any rank-one data and let `Q`, `Λ` and `W = (n, v, w)` be any polynomials.

* `close_sources`: if `Q = 1 + O(1)`, `Λ = I + O(1)` and `Q`, `Λ` satisfy the normalized equation
  through degree four and the force equation through degree three (`SourcePivots`), then the
  recurrence `D.longitudinal`, `D.lambda` agrees with `Q`, `Λ` through degrees four and three.
* `close_shape`: if `W = (x, z, 0) + O(2)`, the tangent, normal and area residuals of `W`
  vanish in degrees `2..4` (resp. `1..3`), the pure `xᵐ` binormal coefficient of `W` is
  `D.f m`, and, when `b ≠ 0`, the column `R_{m1}` of the curl of `W` vanishes (`ShapePivots`),
  then `D.shape 4` agrees with `W` through degree four, and every `D.shape m` through degree
  `m`.

The proof follows the recurrence: at each degree `m` the tangent, normal and binormal pivots
(`tangent_step`, `norm_step`, `area_step`) identify the new coefficients, up to the pure `xᵐ`
binormal one. In L (`b = 0`) the recurrence keeps `D.f m`. Otherwise the curl on the *trial*
shape `addFree m (before m) (D.f m)`, which already agrees with `W` through degree `m`, equals
the curl of `W` (`curl_step`), and its column `i = 1` is `initial m 1 - m(m-1) b K f`
(`change_coeff`); so `D.f m = selectFree m (before m)`. No branch hypothesis and no smoothness
is used. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

/-! ### Coefficient lemmas -/

theorem poly_ext {P Q : Poly} (h : ∀ i j : ℕ, coeff P i j = coeff Q i j) : P = Q := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [finsupp_fin2 e]
  exact h _ _

theorem cf_u_mul_succ (P : Poly) (i j : ℕ) : coeff (u * P) (i + 1) j = coeff P i j := by
  classical
  rw [coeff, u, coeff_X_mul', if_pos (by simp), coeff]
  congr 1
  ext a
  fin_cases a <;> simp

theorem cf_u_mul_zero (P : Poly) (j : ℕ) : coeff (u * P) 0 j = 0 := by
  classical
  rw [coeff, u, coeff_X_mul', if_neg (by simp)]

theorem cf_v_mul_succ (P : Poly) (i j : ℕ) : coeff (v * P) i (j + 1) = coeff P i j := by
  classical
  rw [coeff, v, coeff_X_mul', if_pos (by simp), coeff]
  congr 1
  ext a
  fin_cases a <;> simp

theorem cf_v_mul_zero (P : Poly) (i : ℕ) : coeff (v * P) i 0 = 0 := by
  classical
  rw [coeff, v, coeff_X_mul', if_neg (by simp)]

/-- The Euler operator `x ∂ₓ + z ∂_z`. -/
def euler (P : Poly) : Poly := u * du P + v * dv P

theorem cf_euler (P : Poly) (i j : ℕ) :
    coeff (euler P) i j = (fun _ => ((i + j : ℕ) : ℝ)) * coeff P i j := by
  rw [euler, cf_add]
  have h1 : coeff (u * du P) i j = (fun _ => (i : ℝ)) * coeff P i j := by
    rcases i with _ | i
    · rw [cf_u_mul_zero]; funext l; simp
    · rw [cf_u_mul_succ, cf_du]; funext l; simp
  have h2 : coeff (v * dv P) i j = (fun _ => (j : ℝ)) * coeff P i j := by
    rcases j with _ | j
    · rw [cf_v_mul_zero]; funext l; simp
    · rw [cf_v_mul_succ, cf_dv]; funext l; simp
  rw [h1, h2]
  funext l
  simp only [Pi.add_apply, Pi.mul_apply]
  push_cast
  ring

theorem cf_scalar_mul (r : ℝ) (P : Poly) (i j : ℕ) :
    coeff (scalar r * P) i j = (fun _ => r) * coeff P i j := by
  rw [coeff, scalar, axial, coeff_C_mul]
  rfl

/-- Euler's identity on each degree. -/
theorem degreePart_euler (P : Poly) (m : ℕ) :
    degreePart (euler P) m = scalar (m : ℝ) * degreePart P m := by
  refine poly_ext fun i j => ?_
  rw [cf_scalar_mul, cf_degreePart, cf_degreePart, cf_euler]
  split_ifs with h
  · rw [h]
  · rw [mul_zero]

theorem degreePart_dv (P : Poly) {m : ℕ} (hm : 1 ≤ m) :
    degreePart (dv P) (m - 1) = dv (degreePart P m) := by
  refine poly_ext fun i j => ?_
  rw [cf_degreePart, cf_dv, cf_dv, cf_degreePart]
  by_cases h : i + j = m - 1
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), mul_zero]

theorem cf_integralV_neg (P : Poly) (i j : ℕ) :
    coeff (integralV (-P)) i j = -coeff (integralV P) i j := by
  rcases j with _ | j
  · rw [cf_integralV_zero, cf_integralV_zero, neg_zero]
  · rw [cf_integralV_succ, cf_integralV_succ, cf_neg]
    funext l
    simp only [Pi.neg_apply]
    ring

theorem integralV_neg (P : Poly) : integralV (-P) = -integralV P :=
  poly_ext fun i j => by rw [cf_integralV_neg, cf_neg]

theorem cf_free (f : ℝ → ℝ) (m i j : ℕ) :
    coeff (axial f * u ^ m) i j = if i = m ∧ j = 0 then f else 0 := by
  rw [coeff, coeff_free]
  by_cases h : i = m ∧ j = 0
  · rw [if_pos h, if_pos]
    rw [h.1, h.2]
    simp
  · rw [if_neg h, if_neg]
    intro he
    apply h
    have h0 := congrArg (fun g : Fin 2 →₀ ℕ => g 0) he
    have h1 := congrArg (fun g : Fin 2 →₀ ℕ => g 1) he
    simp at h0 h1
    omega

/-- A homogeneous polynomial of degree `m ≥ 1` is its pure `xᵐ` term plus the `z`-primitive of its
`z`-derivative. -/
theorem degreePart_sub_integralV {m : ℕ} (hm : 1 ≤ m) (P : Poly) :
    degreePart P m - integralV (dv (degreePart P m)) = axial (coeff P m 0) * u ^ m := by
  refine poly_ext fun i j => ?_
  rw [cf_sub, cf_free]
  rcases j with _ | j
  · rw [cf_integralV_zero, sub_zero, cf_degreePart]
    by_cases h : i = m
    · rw [if_pos (by omega), if_pos ⟨h, rfl⟩, h]
    · rw [if_neg (by omega), if_neg (fun h' => h h'.1)]
  · rw [cf_integralV_succ, cf_dv, if_neg (by omega)]
    funext l
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.add_apply, Pi.zero_apply]
    simp only [Pi.natCast_apply, Pi.one_apply]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

theorem degreePart_of_lowDeg {k m : ℕ} {P : Poly} (hP : LowDeg k P) (h : k < m) :
    degreePart P m = 0 :=
  poly_ext fun i j => by
    rw [cf_degreePart, cf_zero]
    split_ifs with he
    · exact hP _ (by rw [degree_single_add_single]; omega)
    · rfl

theorem degreePart_one {m : ℕ} (hm : 1 ≤ m) : degreePart (1 : Poly) m = 0 :=
  poly_ext fun i j => by
    rw [cf_degreePart, cf_one, cf_zero]
    split_ifs <;> first | rfl | omega

theorem degreePart_add (P Q : Poly) (m : ℕ) :
    degreePart (P + Q) m = degreePart P m + degreePart Q m := map_add _ _ _

theorem degreePart_sub (P Q : Poly) (m : ℕ) :
    degreePart (P - Q) m = degreePart P m - degreePart Q m := map_sub _ _ _

theorem degreePart_zero (m : ℕ) : degreePart (0 : Poly) m = 0 := map_zero _

theorem degreePart_zero_of_highOrder {m : ℕ} {P : Poly} (h : HighOrder (m + 1) P) :
    degreePart P m = 0 := by
  have := degreePart_eq_of_highOrder (P := P) (Q := 0) (by simpa using h)
  rwa [degreePart_zero] at this

theorem highOrder_sub_degreePart {m : ℕ} {P : Poly} (h : HighOrder m P) :
    HighOrder (m + 1) (P - degreePart P m) := fun e he => by
  rw [coeff_sub, degreePart, coeff_homogeneousComponent]
  split_ifs with h'
  · exact sub_self _
  · rw [h e (by omega), sub_zero]

theorem degreePart_scalar_mul (r : ℝ) (P : Poly) (m : ℕ) :
    degreePart (scalar r * P) m = scalar r * degreePart P m :=
  poly_ext fun i j => by
    rw [cf_degreePart, cf_scalar_mul, cf_scalar_mul, cf_degreePart]
    split_ifs <;> simp

theorem scalar_inv_mul_cancel {r : ℝ} (hr : r ≠ 0) (P : Poly) : scalar (1 / r) * (scalar r * P) = P := by
  rw [← mul_assoc, ← scalar_mul, one_div, inv_mul_cancel₀ hr, scalar_one, one_mul]

/-! ### The shape -/

/-- The pivot equations of the cumulative shape, for a polynomial displacement `W`. -/
structure ShapePivots (D : Data) (W : Triple) : Prop where
  linear : Close 2 (D.shape 1) W
  tangent : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (u * D.E₁ W + v * D.E₂ W) m = 0
  norm : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (D.normResidual W) m = 0
  area : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → degreePart (D.areaResidual W) (m - 1) = 0
  free : ∀ m : ℕ, 2 ≤ m → m ≤ 4 → coeff W.L m 0 = D.f m
  curl : D.c.b ≠ 0 → ∀ m : ℕ, 2 ≤ m → m ≤ 4 → coeff (D.residual W m) (m - 2) 1 = 0

variable (D : Data)

theorem shaped_shape' {m : ℕ} (hm : 1 ≤ m) : Shaped m (D.shape m) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  exact shaped_shape D i

variable {D}

/-- The tangent solve of `triangular`. -/
theorem tangent_solve {m : ℕ} (hm : 1 ≤ m) {U W : Triple} (hU : Linear U) (hc : Close m U W)
    (hpiv : degreePart (u * D.E₁ W + v * D.E₂ W) m = 0) :
    HighOrder (m + 1)
      (W.T - (U.T - scalar (1 / (m : ℝ)) * degreePart (u * D.E₁ U + v * D.E₂ U) m)) := by
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have h0 := degreePart_zero_of_highOrder (tangent_step D hm hU hc)
  rw [degreePart_sub, degreePart_sub, hpiv] at h0
  have h1 := degreePart_euler (W.T - U.T) m
  rw [euler] at h1
  rw [h1] at h0
  have h2 := scalar_inv_mul_cancel hm0 (degreePart (W.T - U.T) m)
  have e : W.T - (U.T - scalar (1 / (m : ℝ)) * degreePart (u * D.E₁ U + v * D.E₂ U) m) =
      (W.T - U.T) - degreePart (W.T - U.T) m := by
    linear_combination (-1 : Poly) * scalar (1 / (m : ℝ)) * h0 - h2
  rw [e]
  exact highOrder_sub_degreePart hc.T

/-- The normal solve of `triangular`. -/
theorem normal_solve {m : ℕ} (hm : 1 ≤ m) {V W : Triple} (hV : Linear V) (hc : Close m V W)
    (hT : HighOrder (m + 1) (W.T - V.T)) (hpiv : degreePart (D.normResidual W) m = 0) :
    HighOrder (m + 1) (W.N - (V.N + scalar (1 / 2) * degreePart (D.normResidual V) m)) := by
  have h0 := degreePart_zero_of_highOrder (norm_step D hm hV hc hT)
  rw [degreePart_add, degreePart_sub, hpiv, ← scalar_two, degreePart_scalar_mul] at h0
  have h2 := scalar_inv_mul_cancel (r := 2) (by norm_num) (degreePart (W.N - V.N) m)
  have e : W.N - (V.N + scalar (1 / 2) * degreePart (D.normResidual V) m) =
      (W.N - V.N) - degreePart (W.N - V.N) m := by
    linear_combination scalar (1 / 2) * h0 - h2
  rw [e]
  exact highOrder_sub_degreePart hc.N

/-- The binormal solve of `triangular`, completed by the actual pure `xᵐ` coefficient. -/
theorem binormal_solve {m : ℕ} (hm : 2 ≤ m) {Z W : Triple} (hZ : Linear Z) (hc : Close m Z W)
    (hN : HighOrder (m + 1) (W.N - Z.N)) (hT : HighOrder (m + 1) (W.T - Z.T))
    (hpiv : degreePart (D.areaResidual W) (m - 1) = 0) (hZL : coeff Z.L m 0 = 0) :
    HighOrder (m + 1) (W.L - (Z.L - integralV (degreePart (D.areaResidual Z) (m - 1)) +
      axial (coeff W.L m 0) * u ^ m)) := by
  have h0 := degreePart_zero_of_highOrder (m := m - 1)
    (by rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]; exact area_step D hm hZ hc hN hT)
  rw [degreePart_sub, degreePart_sub, hpiv, degreePart_dv _ (by omega)] at h0
  have hA : degreePart (D.areaResidual Z) (m - 1) = -dv (degreePart (W.L - Z.L) m) := by
    linear_combination (-1 : Poly) * h0
  have hc0 : coeff (W.L - Z.L) m 0 = coeff W.L m 0 := by rw [cf_sub, hZL, sub_zero]
  have e : W.L - (Z.L - integralV (degreePart (D.areaResidual Z) (m - 1)) +
      axial (coeff W.L m 0) * u ^ m) =
      ((W.L - Z.L) - degreePart (W.L - Z.L) m) +
      ((degreePart (W.L - Z.L) m - integralV (dv (degreePart (W.L - Z.L) m))) -
        axial (coeff (W.L - Z.L) m 0) * u ^ m) := by
    rw [hA, integralV_neg, hc0]
    ring
  rw [e, degreePart_sub_integralV (by omega), sub_self, add_zero]
  exact highOrder_sub_degreePart hc.L

variable (D)

theorem before_T_eq (m : ℕ) : (D.before m).T = (D.shape (m - 1)).T - scalar (1 / (m : ℝ)) *
    degreePart (u * D.E₁ (D.shape (m - 1)) + v * D.E₂ (D.shape (m - 1))) m := rfl

theorem before_N_eq (m : ℕ) : (D.before m).N = (D.shape (m - 1)).N + scalar (1 / 2) *
    degreePart (D.normResidual ⟨(D.shape (m - 1)).N, (D.shape (m - 1)).L, (D.before m).T⟩) m :=
  rfl

theorem before_L_eq (m : ℕ) : (D.before m).L = (D.shape (m - 1)).L - integralV (degreePart
    (D.areaResidual ⟨(D.before m).N, (D.shape (m - 1)).L, (D.before m).T⟩) (m - 1)) := rfl

/-- One degree: the triangular solve followed by the actual free coefficient agrees with `W`
through degree `m`. -/
theorem close_addFree {m : ℕ} (hm : 2 ≤ m) (h4 : m ≤ 4) {W : Triple} (hP : ShapePivots D W)
    (hprev : Close m (D.shape (m - 1)) W) :
    Close (m + 1) (Data.addFree m (D.before m) (D.f m)) W := by
  have hU : Shaped (m - 1) (D.shape (m - 1)) := shaped_shape' D (by omega)
  have hm1 : 1 ≤ m := by omega
  have eT := before_T_eq D m
  have eN := before_N_eq D m
  have eL := before_L_eq D m
  have hfree := hP.free m hm h4
  have htan := hP.tangent m hm h4
  have hnorm := hP.norm m hm h4
  have harea := hP.area m hm h4
  show Close (m + 1)
    (⟨(D.before m).N, (D.before m).L + axial (D.f m) * u ^ m, (D.before m).T⟩ : Triple) W
  generalize D.before m = B at eT eN eL ⊢
  generalize D.shape (m - 1) = U at hU hprev eT eN eL
  -- tangent
  have hT : HighOrder (m + 1) (W.T - B.T) := by
    rw [eT]
    exact tangent_solve hm1 hU.linear hprev htan
  -- normal
  have hVlin : Linear (⟨U.N, U.L, B.T⟩ : Triple) := by
    refine hU.linear.of_close ⟨?_, ?_, ?_⟩
    · show HighOrder 2 (U.N - U.N)
      rw [sub_self]; exact HighOrder.zero 2
    · show HighOrder 2 (U.L - U.L)
      rw [sub_self]; exact HighOrder.zero 2
    · show HighOrder 2 (B.T - U.T)
      rw [eT, sub_sub_cancel_left]
      exact (((highOrder_degreePart _ m).of_le hm).mul_left _).neg
  have hN : HighOrder (m + 1) (W.N - B.N) := by
    rw [eN]
    exact normal_solve (V := ⟨U.N, U.L, B.T⟩) hm1 hVlin ⟨hprev.N, hprev.L, hT.of_le (by omega)⟩ hT hnorm
  -- binormal
  have hZlin : Linear (⟨B.N, U.L, B.T⟩ : Triple) := by
    refine hVlin.of_close ⟨?_, ?_, ?_⟩
    · show HighOrder 2 (B.N - U.N)
      rw [eN, add_sub_cancel_left]
      exact ((highOrder_degreePart _ m).of_le hm).mul_left _
    · show HighOrder 2 (U.L - U.L)
      rw [sub_self]; exact HighOrder.zero 2
    · show HighOrder 2 (B.T - B.T)
      rw [sub_self]; exact HighOrder.zero 2
  have hZL : coeff U.L m 0 = 0 :=
    hU.low _ (by rw [degree_single_add_single]; omega)
  have hL := binormal_solve (Z := ⟨B.N, U.L, B.T⟩) hm hZlin ⟨hN.of_le (by omega), hprev.L, hT.of_le (by omega)⟩ hN hT
    harea hZL
  rw [hfree] at hL
  refine ⟨hN, ?_, hT⟩
  show HighOrder (m + 1) (W.L - (B.L + axial (D.f m) * u ^ m))
  rw [eL]
  exact hL

/-- The column `i = 1` of the free change. -/
theorem cf_increment_one {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    coeff (D.increment m f) (m - 2) 1 =
      -(fun l => (m : ℝ) * ((m : ℝ) - 1) * D.c.b * D.K l * f l) := by
  simp only [Data.increment]
  rw [cf_sub, cf_free, if_neg (by omega), show m - 2 = (m - 2) from rfl]
  have e : coeff (axial (fun l => (m : ℝ) * ((m : ℝ) - 1) * D.c.b * D.K l * f l) * u ^ (m - 2) * v)
      (m - 2) 1 = fun l => (m : ℝ) * ((m : ℝ) - 1) * D.c.b * D.K l * f l := by
    rw [mul_comm _ v, cf_v_mul_succ, cf_free, if_pos ⟨rfl, rfl⟩]
  rw [e, zero_sub]

/-- In the transverse case the curl column `i = 1` on the trial shape selects the actual free
coefficient. -/
theorem selectFree_eq_of_curl {m : ℕ} (hm : 2 ≤ m) (hb : D.c.b ≠ 0) (hK : ∀ l, D.K l ≠ 0)
    (hcol : coeff (D.residual (Data.addFree m (D.before m) (D.f m)) m) (m - 2) 1 = 0) :
    D.selectFree m (D.before m) = D.f m := by
  funext l
  have h := change_coeff (d := D) hm (D.f m) (i := 1) (by omega) l
  rw [show m - 1 - 1 = m - 2 by omega, hcol, cf_increment_one D hm] at h
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hm1 : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    linarith
  simp only [Data.selectFree, if_neg hb]
  have hden : (m : ℝ) * ((m : ℝ) - 1) * D.c.b * D.K l ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hm0 hm1) hb) (hK l)
  rw [div_eq_iff hden]
  have h' : coeff (D.residual (D.before m) m) (m - 2) 1 l = D.initial m 1 l := by
    simp only [Data.initial, show m - 1 - 1 = m - 2 by omega]
  rw [h']
  simp only [Pi.zero_apply, Pi.neg_apply] at h
  linarith

theorem shape_close (hK : ∀ l, D.K l ≠ 0) {W : Triple} (hP : ShapePivots D W) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 4 → Close (m + 1) (D.shape m) W
  | 0, h, _ => absurd h (by norm_num)
  | 1, _, _ => hP.linear
  | m + 2, _, h4 => by
    have hprev := shape_close hK hP (m + 1) (by omega) (by omega)
    have hc := close_addFree D (m := m + 2) (by omega) h4 hP hprev
    have hsel : D.selectFree (m + 2) (D.before (m + 2)) = D.f (m + 2) := by
      by_cases hb : D.c.b = 0
      · exact selectFree_of_b D hb _ _
      · refine selectFree_eq_of_curl D (by omega) hb hK ?_
        have hlin : Linear (Data.addFree (m + 2) (D.before (m + 2)) (D.f (m + 2))) :=
          (shaped_addFree (by omega) (shaped_before D (by omega)) _).linear
        rw [← curl_step D (by omega) hlin hc]
        exact hP.curl hb (m + 2) (by omega) h4
    rw [shape_eq_addFree D (by omega), hsel]
    exact hc

/-! ### The two source equations -/

/-- The pairing profile minus one, `a(H) - 1`, through `H²`. -/
def aTail (D : Data) : Poly :=
  scalar (-2 * D.c.I - D.c.P) * D.potential + scalar (D.c.A₁ / 2) * D.potential ^ 2

/-- The pressure slope `p'(H)` through `H`. -/
def pSlope (D : Data) : Poly := scalar D.c.P + scalar D.c.P₁ * D.potential

/-- The pairing slope `a'(H)` through `H`. -/
def aSlope (D : Data) : Poly := scalar (-2 * D.c.I - D.c.P) + scalar D.c.A₁ * D.potential

/-- The normalized equation `a(H) q = 1 - Λ E H` through degree four and the force equation
`(2 + E) Λ = -p'(H)/F - q a'(H)` through degree three, with the constant terms. -/
structure SourcePivots (D : Data) (Q Λ : Poly) : Prop where
  speed : HighOrder 1 (Q - 1)
  lambda : HighOrder 1 (Λ - scalar D.c.I)
  normalized : HighOrder 5 (Q - 1 + aTail D * Q + Λ * euler D.potential)
  force : HighOrder 4 (2 * Λ + euler Λ + Data.invF * pSlope D + Q * aSlope D)

theorem nextQ_eq (q Λ : Poly) (m : ℕ) :
    D.nextQ q Λ m = q + degreePart (-aTail D * q - Λ * euler D.potential) m := rfl

theorem sources_succ (i : ℕ) : D.sources (i + 1) =
    (D.nextQ (D.sources i).1 (D.sources i).2 (i + 1),
      (D.sources i).2 + scalar (1 / ((i : ℝ) + 3)) * degreePart (-Data.invF * pSlope D -
        D.nextQ (D.sources i).1 (D.sources i).2 (i + 1) * aSlope D) (i + 1)) := rfl

theorem highOrder_euler {k : ℕ} (hk : 1 ≤ k) {P : Poly} (hP : HighOrder k P) :
    HighOrder k (euler P) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h1 := highOrder_u.mul (highOrder_du hP)
  have h2 := highOrder_v.mul (highOrder_dv hP)
  rw [add_comm 1 j] at h1 h2
  exact h1.add h2

theorem highOrder_aTail : HighOrder 2 (aTail D) := by
  have hH := highOrder_potential D
  have h2 : HighOrder 2 (D.potential ^ 2) := by rw [sq]; exact (hH.mul hH).of_le (by norm_num)
  exact (hH.mul_left _).add (h2.mul_left _)

theorem lowDeg_C (c : ℝ → ℝ) : LowDeg 0 (C c : Poly) := by
  simpa using lowDeg_C_mul_X_pow c 0 0

/-- One degree of the axial speed. -/
theorem nextQ_close {m : ℕ} (hm : 1 ≤ m) (h4 : m ≤ 4) {Q Λ q lam : Poly}
    (hP : SourcePivots D Q Λ) (hq : HighOrder m (Q - q)) (hl : HighOrder m (Λ - lam))
    (hlow : LowDeg (m - 1) q) :
    HighOrder (m + 1) (Q - D.nextQ q lam m) ∧ LowDeg m (D.nextQ q lam m) := by
  have hN := degreePart_zero_of_highOrder (m := m) (hP.normalized.of_le (by omega))
  have hdiff : HighOrder (m + 1) ((-aTail D * q - lam * euler D.potential) -
      (-aTail D * Q - Λ * euler D.potential)) := by
    have e : (-aTail D * q - lam * euler D.potential) - (-aTail D * Q - Λ * euler D.potential) =
        aTail D * (Q - q) + (Λ - lam) * euler D.potential := by ring
    rw [e]
    exact (((highOrder_aTail D).mul hq).of_le (by omega)).add
      ((hl.mul (highOrder_euler (by norm_num) (highOrder_potential D))).of_le (by omega))
  have h1 := degreePart_eq_of_highOrder hdiff
  have hq0 : degreePart q m = 0 := degreePart_of_lowDeg hlow (by omega)
  have h2 : degreePart (-aTail D * q - lam * euler D.potential) m = degreePart (Q - q) m := by
    rw [h1]
    have e : -aTail D * Q - Λ * euler D.potential =
        (Q - q) + q - 1 - (Q - 1 + aTail D * Q + Λ * euler D.potential) := by ring
    rw [e, degreePart_sub, hN, degreePart_sub, degreePart_add, hq0, degreePart_one hm]
    ring
  constructor
  · rw [nextQ_eq, h2]
    have e : Q - (q + degreePart (Q - q) m) = (Q - q) - degreePart (Q - q) m := by ring
    rw [e]
    exact highOrder_sub_degreePart hq
  · rw [nextQ_eq]
    exact (hlow.mono (by omega)).add (lowDeg_degreePart _ m)

/-- One degree of `Λ`, after the axial speed of the same degree. -/
theorem lambda_close {m : ℕ} (hm : 1 ≤ m) (h3 : m ≤ 3) {Q Λ q' lam : Poly}
    (hP : SourcePivots D Q Λ) (hq : HighOrder (m + 1) (Q - q')) (hl : HighOrder m (Λ - lam))
    (hlow : LowDeg (m - 1) lam) {r : ℝ} (hr : r = (m : ℝ) + 2) :
    HighOrder (m + 1) (Λ - (lam + scalar (1 / r) *
        degreePart (-Data.invF * pSlope D - q' * aSlope D) m)) ∧
      LowDeg m (lam + scalar (1 / r) * degreePart (-Data.invF * pSlope D - q' * aSlope D) m) := by
  have hF := degreePart_zero_of_highOrder (m := m) (hP.force.of_le (by omega))
  have hdiff : HighOrder (m + 1) ((-Data.invF * pSlope D - q' * aSlope D) -
      (-Data.invF * pSlope D - Q * aSlope D)) := by
    have e : (-Data.invF * pSlope D - q' * aSlope D) - (-Data.invF * pSlope D - Q * aSlope D) =
        (Q - q') * aSlope D := by ring
    rw [e]
    exact hq.mul_right _
  have hl0 : degreePart lam m = 0 := degreePart_of_lowDeg hlow (by omega)
  have h2 : degreePart (-Data.invF * pSlope D - q' * aSlope D) m =
      scalar r * degreePart (Λ - lam) m := by
    rw [degreePart_eq_of_highOrder hdiff]
    have e : -Data.invF * pSlope D - Q * aSlope D =
        scalar 2 * Λ + euler Λ - (2 * Λ + euler Λ + Data.invF * pSlope D + Q * aSlope D) := by
      rw [scalar_two]; ring
    rw [e, degreePart_sub, hF, degreePart_add, degreePart_scalar_mul, degreePart_euler,
      degreePart_sub, hl0, hr, scalar_add]
    push_cast
    ring
  have hr0 : r ≠ 0 := by rw [hr]; positivity
  constructor
  · rw [h2, scalar_inv_mul_cancel hr0]
    have e : Λ - (lam + degreePart (Λ - lam) m) = (Λ - lam) - degreePart (Λ - lam) m := by ring
    rw [e]
    exact highOrder_sub_degreePart hl
  · exact (hlow.mono (by omega)).add (LowDeg.C_mul _ (lowDeg_degreePart _ m))

theorem sources_close {Q Λ : Poly} (hP : SourcePivots D Q Λ) : ∀ i : ℕ, i ≤ 3 →
    HighOrder (i + 1) (Q - (D.sources i).1) ∧ HighOrder (i + 1) (Λ - (D.sources i).2) ∧
      LowDeg i (D.sources i).1 ∧ LowDeg i (D.sources i).2
  | 0, _ => by
    refine ⟨hP.speed, hP.lambda, ?_, ?_⟩
    · show LowDeg 0 (1 : Poly)
      simpa using lowDeg_C 1
    · show LowDeg 0 (scalar D.c.I)
      exact lowDeg_C _
  | i + 1, hi => by
    obtain ⟨hq, hl, hlq, hll⟩ := sources_close hP i (by omega)
    have hQ := nextQ_close D (m := i + 1) (by omega) (by omega) hP hq hl
      (by simpa using hlq)
    have hL := lambda_close D (m := i + 1) (by omega) (by omega) hP hQ.1 hl (by simpa using hll)
      (r := (i : ℝ) + 3) (by push_cast; ring)
    rw [sources_succ]
    exact ⟨hQ.1, hL.1, hQ.2, hL.2⟩

/-- The source recurrence agrees with any `Q`, `Λ` satisfying the source pivots: `q` through degree
four and `Λ` through degree three. -/
theorem longitudinal_close {Q Λ : Poly} (hP : SourcePivots D Q Λ) :
    HighOrder 5 (Q - D.longitudinal) ∧ HighOrder 4 (Λ - D.lambda) := by
  obtain ⟨hq, hl, hlq, hll⟩ := sources_close D hP 3 le_rfl
  exact ⟨(nextQ_close D (m := 4) (by norm_num) le_rfl hP hq (hl.of_le (by norm_num)) hlq).1, hl⟩

end

end QS.RankDisk
