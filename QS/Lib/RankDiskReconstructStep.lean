module

public import QS.Lib.RankDiskChange
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! One degree of the recurrence of `RankOneDisk`, compared with any other polynomial displacement.

Let `U` be a displacement with linear part `(x, z, 0)` (`Linear`) and `U'` any other triple with
`U' - U = O(m)`. Then, for the recurrence data `d` (`q = 1 + O(1)`, `H = O(2)`):

* `tangent_step`: `x E₁ + z E₂` changes by the Euler derivative of the tangent change, modulo
  `O(m+1)`;
* `norm_step`: if moreover the tangent change is `O(m+1)`, `|W|² - 1/F` changes by `-2` times the
  normal change, modulo `O(m+1)`;
* `area_step`: if the normal and tangent changes are `O(m+1)`, `det(Uₓ, U_z, W) - q/F` changes
  by the `z`-derivative of the binormal change, modulo `O(m)`;
* `curl_step`: if `U' - U = O(m+1)`, the curl of degree `m-1` is unchanged.

No smoothness is used: `D` is compared only coefficientwise (`highOrder_D_sub`). These are the
four pivots of `triangular` and the trial column of `selectFree`, in the form used by the
induction of `RankDiskReconstruct` and reusable for `rows`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

/-- Linear part `(x, z, 0)`. -/
structure Linear (U : Triple) : Prop where
  N : HighOrder 2 (U.N - u)
  L : HighOrder 2 (U.L - v)
  T : HighOrder 2 U.T

theorem Shaped.linear {k : ℕ} {U : Triple} (h : Shaped k U) : Linear U := ⟨h.N, h.L, h.T⟩

/-- Componentwise `U' - U = O(k)`. -/
structure Close (k : ℕ) (U U' : Triple) : Prop where
  N : HighOrder k (U'.N - U.N)
  L : HighOrder k (U'.L - U.L)
  T : HighOrder k (U'.T - U.T)

theorem Close.of_le {a b : ℕ} {U U' : Triple} (h : a ≤ b) (hc : Close b U U') : Close a U U' :=
  ⟨hc.N.of_le h, hc.L.of_le h, hc.T.of_le h⟩

theorem Close.symm {k : ℕ} {U U' : Triple} (hc : Close k U U') : Close k U' U := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hc.N.neg
  · simpa using hc.L.neg
  · simpa using hc.T.neg

theorem Close.trans {k : ℕ} {U U' U'' : Triple} (h1 : Close k U U') (h2 : Close k U' U'') :
    Close k U U'' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h1.N.add h2.N
  · simpa using h1.L.add h2.L
  · simpa using h1.T.add h2.T

theorem Close.refl (k : ℕ) (U : Triple) : Close k U U := ⟨by simp [HighOrder.zero],
  by simp [HighOrder.zero], by simp [HighOrder.zero]⟩

theorem Linear.of_close {U U' : Triple} (hU : Linear U) (hc : Close 2 U U') : Linear U' := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using hc.N.add hU.N
  · simpa using hc.L.add hU.L
  · simpa using hc.T.add hU.T

theorem highOrder_D_sub {k : ℕ} {P Q : Poly} (h : HighOrder k (P - Q)) :
    HighOrder k (D P - D Q) := fun e he => by
  rw [coeff_sub, coeff_D, coeff_D, coeff_eq_of_highOrder_sub h he, sub_self]

theorem highOrder_one_of_two {P Q : Poly} (h : HighOrder 2 (P - Q)) (hQ : HighOrder 1 Q) :
    HighOrder 1 P := by
  simpa using (h.of_le (by norm_num)).add hQ

variable (d : Data)

theorem advect_sub (a b : Poly) : d.advect a - d.advect b =
    d.longitudinal * (D a - D b) - dv d.potential * du (a - b) +
      (du d.potential + d.longitudinal * axial (deriv d.s) * u) * dv (a - b) := by
  rw [advect_eq, advect_eq, du_sub, dv_sub]
  ring

theorem highOrder_du_potential : HighOrder 1 (du d.potential) :=
  highOrder_du (highOrder_potential d)

theorem highOrder_dv_potential : HighOrder 1 (dv d.potential) :=
  highOrder_dv (highOrder_potential d)

theorem highOrder_advect_sub {k : ℕ} (hk : 1 ≤ k) {a b : Poly} (h : HighOrder k (a - b)) :
    HighOrder k (d.advect a - d.advect b) := by
  rw [advect_sub]
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  refine (((highOrder_D_sub h).mul_left _).sub ?_).add ?_
  · exact ((highOrder_dv_potential d).mul (highOrder_du h)).of_le (by omega)
  · exact (((highOrder_du_potential d).add ((highOrder_u.mul_left _))).mul
      (highOrder_dv h)).of_le (by omega)

theorem highOrder_advect {k : ℕ} (hk : 1 ≤ k) {a : Poly} (h : HighOrder k a) :
    HighOrder k (d.advect a) := by
  have := highOrder_advect_sub d hk (b := 0) (by simpa using h)
  have e : d.advect 0 = 0 := by
    rw [advect_eq]
    have hD : D (0 : Poly) = 0 := by
      refine MvPolynomial.ext _ _ fun e => ?_
      rw [coeff_D, MvPolynomial.coeff_zero]
      exact (deriv_const' (0 : ℝ))
    rw [hD, du_zero, dv_zero]
    ring
  rwa [e, sub_zero] at this

/-! ### The velocity at degree zero is the unit tangent -/

theorem Linear.N1 {U : Triple} (hU : Linear U) : HighOrder 1 U.N :=
  highOrder_one_of_two hU.N highOrder_u

theorem Linear.L1 {U : Triple} (hU : Linear U) : HighOrder 1 U.L :=
  highOrder_one_of_two hU.L highOrder_v

theorem Linear.T1 {U : Triple} (hU : Linear U) : HighOrder 1 U.T := hU.T.of_le (by norm_num)

theorem velocity_N_ho {U : Triple} (hU : Linear U) : HighOrder 1 (d.velocity U).N := by
  rw [velocity_N]
  refine (highOrder_advect d le_rfl hU.N1).add ((((hU.N1.mul_left _).sub
    (hU.L1.mul_left _)).add (hU.T1.mul_left _)).mul_left _)

theorem velocity_L_ho {U : Triple} (hU : Linear U) : HighOrder 1 (d.velocity U).L := by
  rw [velocity_L]
  exact (highOrder_advect d le_rfl hU.L1).add (((hU.L1.mul_left _).add
    (hU.N1.mul_left _)).mul_left _)

theorem velocity_T_ho {U : Triple} (hU : Linear U) : HighOrder 1 ((d.velocity U).T - 1) := by
  rw [velocity_T]
  have e : d.advect U.T + d.longitudinal * (1 - U.N) - 1 =
      d.advect U.T + (d.longitudinal - 1) - d.longitudinal * U.N := by ring
  rw [e]
  exact ((highOrder_advect d le_rfl hU.T1).add (highOrder_longitudinal d)).sub
    (hU.N1.mul_left _)

/-! ### Velocity differences -/

theorem velocity_N_sub (U U' : Triple) : (d.velocity U').N - (d.velocity U).N =
    (d.advect U'.N - d.advect U.N) + d.longitudinal * (-axial d.L₀ * (U'.N - U.N) -
      axial d.K * axial d.τ * (U'.L - U.L) + axial d.K * (U'.T - U.T)) := by
  rw [velocity_N, velocity_N]
  ring

theorem velocity_L_sub (U U' : Triple) : (d.velocity U').L - (d.velocity U).L =
    (d.advect U'.L - d.advect U.L) + d.longitudinal * (axial d.L₀ * (U'.L - U.L) +
      axial (fun l => d.τ l / d.K l) * (U'.N - U.N)) := by
  rw [velocity_L, velocity_L]
  ring

theorem velocity_T_sub (U U' : Triple) : (d.velocity U').T - (d.velocity U).T =
    (d.advect U'.T - d.advect U.T) - d.longitudinal * (U'.N - U.N) := by
  rw [velocity_T, velocity_T]
  ring

theorem Close.velocity {k : ℕ} (hk : 1 ≤ k) {U U' : Triple} (hc : Close k U U') :
    Close k (d.velocity U) (d.velocity U') := by
  refine ⟨?_, ?_, ?_⟩
  · rw [velocity_N_sub]
    exact (highOrder_advect_sub d hk hc.N).add ((((hc.N.mul_left _).sub (hc.L.mul_left _)).add
      (hc.T.mul_left _)).mul_left _)
  · rw [velocity_L_sub]
    exact (highOrder_advect_sub d hk hc.L).add (((hc.L.mul_left _).add
      (hc.N.mul_left _)).mul_left _)
  · rw [velocity_T_sub]
    exact (highOrder_advect_sub d hk hc.T).sub (hc.N.mul_left _)

/-- The tangent velocity change is `-` the normal change, one order better when the tangent and
normal changes are. -/
theorem velocity_T_sub_ho {k : ℕ} (hk : 1 ≤ k) {U U' : Triple} (hN : HighOrder k (U'.N - U.N))
    (hT : HighOrder (k + 1) (U'.T - U.T)) :
    HighOrder (k + 1) ((d.velocity U').T - (d.velocity U).T + (U'.N - U.N)) := by
  rw [velocity_T_sub]
  have e : d.advect U'.T - d.advect U.T - d.longitudinal * (U'.N - U.N) + (U'.N - U.N) =
      d.advect U'.T - d.advect U.T - (d.longitudinal * (U'.N - U.N) - (U'.N - U.N)) := by ring
  rw [e]
  exact (highOrder_advect_sub d (by omega) hT).sub (highOrder_longitudinal_mul d hN)

/-! ### The four pivots -/

theorem metric_sub (W W' X X' : Triple) : d.metric W' X' - d.metric W X =
    axial (fun l => (d.K l)⁻¹) * ((W'.N - W.N) * X'.N + W.N * (X'.N - X.N)) +
    axial d.K * ((W'.L - W.L) * X'.L + W.L * (X'.L - X.L)) +
    ((W'.T - W.T) * X'.T + (W.T - 1) * (X'.T - X.T)) + (X'.T - X.T) := by
  rw [metric_eq, metric_eq]
  ring

/-- `E₁` and `E₂` change by the gradient of the tangent change, modulo `O(k)`. -/
theorem E_sub_ho {k : ℕ} (hk : 1 ≤ k) {U U' : Triple} (hU : Linear U) (hc : Close k U U') :
    HighOrder k (d.E₁ U' - d.E₁ U - du (U'.T - U.T)) ∧
      HighOrder k (d.E₂ U' - d.E₂ U - dv (U'.T - U.T)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hW := hc.velocity d hk
  have hN := velocity_N_ho d hU
  have hL := velocity_L_ho d hU
  have hT := velocity_T_ho d hU
  constructor
  · have e : d.E₁ U' - d.E₁ U - du (U'.T - U.T) = d.metric (d.velocity U') (Xu U') -
        d.metric (d.velocity U) (Xu U) - du (U'.T - U.T) := by
      rw [E₁_eq, E₁_eq]; ring
    rw [e, metric_sub]
    simp only [Xu_N, Xu_L, Xu_T, ← du_sub]
    have e2 : ∀ A B C : Poly, A + B + C + du (U'.T - U.T) - du (U'.T - U.T) = A + B + C := by
      intros; ring
    rw [e2]
    refine ((((hW.N.mul_right _).add ?_).mul_left _).add
      (((hW.L.mul_right _).add ?_).mul_left _)).add ((hW.T.mul_right _).add ?_)
    · exact (hN.mul (highOrder_du hc.N)).of_le (by omega)
    · exact (hL.mul (highOrder_du hc.L)).of_le (by omega)
    · exact (hT.mul (highOrder_du hc.T)).of_le (by omega)
  · have e : d.E₂ U' - d.E₂ U - dv (U'.T - U.T) = d.metric (d.velocity U') (Xv U') -
        d.metric (d.velocity U) (Xv U) - dv (U'.T - U.T) := by
      rw [E₂_eq, E₂_eq]; ring
    rw [e, metric_sub]
    simp only [Xv_N, Xv_L, Xv_T, ← dv_sub]
    have e2 : ∀ A B C : Poly, A + B + C + dv (U'.T - U.T) - dv (U'.T - U.T) = A + B + C := by
      intros; ring
    rw [e2]
    refine ((((hW.N.mul_right _).add ?_).mul_left _).add
      (((hW.L.mul_right _).add ?_).mul_left _)).add ((hW.T.mul_right _).add ?_)
    · exact (hN.mul (highOrder_dv hc.N)).of_le (by omega)
    · exact (hL.mul (highOrder_dv hc.L)).of_le (by omega)
    · exact (hT.mul (highOrder_dv hc.T)).of_le (by omega)

/-- The tangent pivot: `x E₁ + z E₂` changes by the Euler derivative of the tangent change. -/
theorem tangent_step {m : ℕ} (hm : 1 ≤ m) {U U' : Triple} (hU : Linear U) (hc : Close m U U') :
    HighOrder (m + 1) ((u * d.E₁ U' + v * d.E₂ U') - (u * d.E₁ U + v * d.E₂ U) -
      (u * du (U'.T - U.T) + v * dv (U'.T - U.T))) := by
  obtain ⟨h1, h2⟩ := E_sub_ho d hm hU hc
  have e : (u * d.E₁ U' + v * d.E₂ U') - (u * d.E₁ U + v * d.E₂ U) -
      (u * du (U'.T - U.T) + v * dv (U'.T - U.T)) =
      u * (d.E₁ U' - d.E₁ U - du (U'.T - U.T)) + v * (d.E₂ U' - d.E₂ U - dv (U'.T - U.T)) := by
    ring
  rw [e, add_comm m 1]
  exact (highOrder_u.mul h1).add (highOrder_v.mul h2)

theorem normResidual_eq (U : Triple) :
    d.normResidual U = d.metric (d.velocity U) (d.velocity U) - Data.invF := rfl

theorem areaResidual_eq (U : Triple) :
    d.areaResidual U = det (Xu U) (Xv U) (d.velocity U) - d.longitudinal * Data.invF := rfl

theorem residual_eq (U : Triple) (m : ℕ) :
    d.residual U m = degreePart (du (d.E₂ U) - dv (d.E₁ U)) (m - 1) := rfl

/-- Generic expansion of the change of `|W|²` around `W ≈ (0, 0, 1)`. -/
theorem metric_self_ho {m : ℕ} (hm : 1 ≤ m) (W W' : Triple) (X : Poly)
    (hN : HighOrder 1 W.N) (hL : HighOrder 1 W.L) (hT : HighOrder 1 (W.T - 1))
    (dN : HighOrder m (W'.N - W.N)) (dL : HighOrder m (W'.L - W.L))
    (dT : HighOrder m (W'.T - W.T)) (dTX : HighOrder (m + 1) (W'.T - W.T + X)) :
    HighOrder (m + 1) (d.metric W' W' - d.metric W W + 2 * X) := by
  have e : d.metric W' W' - d.metric W W + 2 * X =
      axial (fun l => (d.K l)⁻¹) * ((W'.N - W.N) * (W'.N - W.N) + 2 * W.N * (W'.N - W.N)) +
      axial d.K * ((W'.L - W.L) * (W'.L - W.L) + 2 * W.L * (W'.L - W.L)) +
      ((W'.T - W.T) * (W'.T - W.T) + 2 * (W.T - 1) * (W'.T - W.T)) +
      2 * (W'.T - W.T + X) := by
    rw [metric_eq, metric_eq]
    ring
  rw [e]
  have hsq : ∀ {P : Poly}, HighOrder m P → HighOrder (m + 1) (P * P) := fun h =>
    (h.mul h).of_le (by omega)
  have hlin : ∀ {P Q : Poly}, HighOrder 1 P → HighOrder m Q → HighOrder (m + 1) (2 * P * Q) :=
    fun hP hQ => by
      rw [mul_assoc, add_comm]
      exact (hP.mul hQ).mul_left _
  exact (((((hsq dN).add (hlin hN dN)).mul_left _).add
    (((hsq dL).add (hlin hL dL)).mul_left _)).add
    ((hsq dT).add (hlin hT dT))).add (dTX.mul_left _)

/-- The normal pivot: with the tangent change `O(m+1)`, `|W|² - 1/F` changes by `-2` times the
normal change, modulo `O(m+1)`. -/
theorem norm_step {m : ℕ} (hm : 1 ≤ m) {U U' : Triple} (hU : Linear U) (hc : Close m U U')
    (hT : HighOrder (m + 1) (U'.T - U.T)) :
    HighOrder (m + 1) (d.normResidual U' - d.normResidual U + 2 * (U'.N - U.N)) := by
  have hW := hc.velocity d hm
  have e : d.normResidual U' - d.normResidual U + 2 * (U'.N - U.N) =
      d.metric (d.velocity U') (d.velocity U') - d.metric (d.velocity U) (d.velocity U) +
        2 * (U'.N - U.N) := by
    rw [normResidual_eq, normResidual_eq]
    ring
  rw [e]
  exact metric_self_ho d hm _ _ _ (velocity_N_ho d hU) (velocity_L_ho d hU) (velocity_T_ho d hU)
    hW.N hW.L hW.T (velocity_T_sub_ho d hm hc.N hT)

/-- Generic expansion of the change of a determinant around `(e₁, e₂, e₃)`. -/
theorem det_expand (a b c a' b' c' : Triple) : det a' b' c' - det a b c - (b'.L - b.L) =
    ((a'.L - a.L) * b'.T - (a'.T - a.T) * b'.L) * c'.N +
    ((a'.T - a.T) * b'.N - (a'.N - a.N) * b'.T) * c'.L +
    ((a'.N - a.N) * b'.L - (a'.L - a.L) * b'.N) * c'.T +
    ((a.L * (b'.T - b.T) - a.T * (b'.L - b.L)) * c'.N +
      (a.T * (b'.N - b.N) - a.N * (b'.T - b.T)) * c'.L +
      ((a.N - 1) * c'.T + (c'.T - 1)) * (b'.L - b.L) -
      a.L * (b'.N - b.N) * c'.T) +
    ((a.L * b.T - a.T * b.L) * (c'.N - c.N) +
      (a.T * b.N - a.N * b.T) * (c'.L - c.L) +
      (a.N * b.L - a.L * b.N) * (c'.T - c.T)) := by
  simp only [det]
  ring

theorem det_expand_ho {j : ℕ} (a b c a' b' c' : Triple)
    (A1 : HighOrder (j + 1) (a'.N - a.N)) (A2 : HighOrder j (a'.L - a.L))
    (A3 : HighOrder j (a'.T - a.T)) (B1 : HighOrder j (b'.N - b.N))
    (B2 : HighOrder j (b'.L - b.L)) (B3 : HighOrder (j + 1) (b'.T - b.T))
    (C1 : HighOrder (j + 1) (c'.N - c.N)) (C2 : HighOrder (j + 1) (c'.L - c.L))
    (C3 : HighOrder (j + 1) (c'.T - c.T))
    (aN : HighOrder 1 (a.N - 1)) (aL : HighOrder 1 a.L) (aT : HighOrder 1 a.T)
    (b'N : HighOrder 1 b'.N) (c'N : HighOrder 1 c'.N) (c'L : HighOrder 1 c'.L)
    (c'T : HighOrder 1 (c'.T - 1)) :
    HighOrder (j + 1) (det a' b' c' - det a b c - (b'.L - b.L)) := by
  rw [det_expand]
  have t1 := ((((A2.mul_right b'.T).sub (A3.mul_right b'.L)).mul c'N).add
      (((A3.mul_right b'.N).sub ((A1.mul_right b'.T).of_le (by omega))).mul c'L)).add
      (((A1.mul_right b'.L).sub (A2.mul b'N)).mul_right c'.T)
  have h1 : HighOrder (j + 1) (a.L * (b'.T - b.T) - a.T * (b'.L - b.L)) :=
    (B3.mul_left _).sub ((aT.mul B2).of_le (by omega))
  have h2 : HighOrder (j + 1) (a.T * (b'.N - b.N) - a.N * (b'.T - b.T)) :=
    ((aT.mul B1).of_le (by omega)).sub (B3.mul_left _)
  have h3 : HighOrder (j + 1) (((a.N - 1) * c'.T + (c'.T - 1)) * (b'.L - b.L)) :=
    (((aN.mul_right _).add c'T).mul B2).of_le (by omega)
  have h4 : HighOrder (j + 1) (a.L * (b'.N - b.N) * c'.T) :=
    ((aL.mul B1).of_le (by omega)).mul_right _
  have t2 := (((h1.mul_right c'.N).add (h2.mul_right c'.L)).add h3).sub h4
  have t3 := ((C1.mul_left (a.L * b.T - a.T * b.L)).add
    (C2.mul_left (a.T * b.N - a.N * b.T))).add (C3.mul_left (a.N * b.L - a.L * b.N))
  exact (t1.add t2).add t3

/-- The binormal pivot: with the normal and tangent changes `O(m+1)`, the area residual changes by
the `z`-derivative of the binormal change, modulo `O(m)`. -/
theorem area_step {m : ℕ} (hm : 2 ≤ m) {U U' : Triple} (hU : Linear U) (hc : Close m U U')
    (hN : HighOrder (m + 1) (U'.N - U.N)) (hT : HighOrder (m + 1) (U'.T - U.T)) :
    HighOrder m (d.areaResidual U' - d.areaResidual U - dv (U'.L - U.L)) := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have hU' : Linear U' := hU.of_close (hc.of_le hm)
  have hW := hc.velocity d (by omega)
  have e : d.areaResidual U' - d.areaResidual U - dv (U'.L - U.L) =
      det (Xu U') (Xv U') (d.velocity U') - det (Xu U) (Xv U) (d.velocity U) -
        ((Xv U').L - (Xv U).L) := by
    rw [areaResidual_eq, areaResidual_eq, Xv_L, Xv_L, dv_sub]
    ring
  rw [e]
  refine det_expand_ho _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ hW.N hW.L hW.T ?_ ?_ ?_ ?_
    (velocity_N_ho d hU') (velocity_L_ho d hU') (velocity_T_ho d hU')
  · rw [Xu_N, Xu_N, ← du_sub]; exact highOrder_du hN
  · rw [Xu_L, Xu_L, ← du_sub]; exact highOrder_du hc.L
  · rw [Xu_T, Xu_T, ← du_sub]; exact highOrder_du hc.T
  · rw [Xv_N, Xv_N, ← dv_sub]; exact highOrder_dv hc.N
  · rw [Xv_L, Xv_L, ← dv_sub]; exact highOrder_dv hc.L
  · rw [Xv_T, Xv_T, ← dv_sub]; exact highOrder_dv hT
  · have := highOrder_du hU.N
    rwa [du_sub, du_u] at this
  · have := highOrder_du hU.L
    rwa [du_sub, du_v, sub_zero] at this
  · exact highOrder_du hU.T
  · have := highOrder_dv hU'.N
    rwa [dv_sub, dv_u, sub_zero] at this

theorem degreePart_eq_of_highOrder {m : ℕ} {P Q : Poly} (h : HighOrder (m + 1) (P - Q)) :
    degreePart P m = degreePart Q m := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [degreePart, degreePart, coeff_homogeneousComponent, coeff_homogeneousComponent]
  split_ifs with he
  · exact coeff_eq_of_highOrder_sub h (e := e) (by omega)
  · rfl

theorem du_dv_comm (P : Poly) : du (dv P) = dv (du P) := MvPolynomial.pderiv_comm 0 1 P

/-- The curl pivot: a change `O(m+1)` leaves the curl of degree `m-1` unchanged. Only the gradient
of the tangent change enters `E` at degree `m`, and the curl kills it. -/
theorem curl_step {m : ℕ} (hm : 1 ≤ m) {U U' : Triple} (hU : Linear U)
    (hc : Close (m + 1) U U') : d.residual U' m = d.residual U m := by
  obtain ⟨h1, h2⟩ := E_sub_ho d (by omega) hU hc
  have key : HighOrder m ((du (d.E₂ U') - dv (d.E₁ U')) - (du (d.E₂ U) - dv (d.E₁ U))) := by
    have e : (du (d.E₂ U') - dv (d.E₁ U')) - (du (d.E₂ U) - dv (d.E₁ U)) =
        du (d.E₂ U' - d.E₂ U - dv (U'.T - U.T)) - dv (d.E₁ U' - d.E₁ U - du (U'.T - U.T)) := by
      have hcomm := du_dv_comm (U'.T - U.T)
      simp only [du_sub, dv_sub] at hcomm ⊢
      linear_combination hcomm
    rw [e]
    exact (highOrder_du h2).sub (highOrder_dv h1)
  rw [residual_eq, residual_eq]
  exact degreePart_eq_of_highOrder (by rw [Nat.sub_add_cancel hm]; exact key)

end

end QS.RankDisk
