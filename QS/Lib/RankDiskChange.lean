module

public import QS.Defs.RankOneRows
public import QS.Lib.RankDiskOrder
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-! The free change of the curl columns of `RankOneDisk` (`FreeIdentitiesOn.change`).

Adding `f xᵐ` to the binormal component of `before m` changes the degree `m-1` curl by exactly
`increment m f`. The identity is exact as polynomials with function coefficients: it uses only
that `q = 1 + O(1)`, `H = H₂ + O(3)`, and that `before m` is `(x, z, 0) + O(2)` without a pure
`xᵐ` binormal term. Neither the tilt law nor smoothness of `f` is needed. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne MvPolynomial

noncomputable section

variable (d : Data)

/-! ### Unfolding lemmas -/

theorem velocity_N (U : Triple) : (d.velocity U).N = d.advect U.N + d.longitudinal *
    (-axial d.L₀ * U.N - axial d.K * axial d.τ * U.L + axial d.K * U.T) := rfl

theorem velocity_L (U : Triple) : (d.velocity U).L = d.advect U.L + d.longitudinal *
    (axial d.L₀ * U.L + axial (fun l => d.τ l / d.K l) * U.N) := rfl

theorem velocity_T (U : Triple) :
    (d.velocity U).T = d.advect U.T + d.longitudinal * (1 - U.N) := rfl

theorem advect_eq (a : Poly) : d.advect a = d.longitudinal * D a - dv d.potential * du a +
    (du d.potential + d.longitudinal * axial (deriv d.s) * u) * dv a := rfl

theorem metric_eq (a b : Triple) : d.metric a b =
    axial (fun l => (d.K l)⁻¹) * a.N * b.N + axial d.K * a.L * b.L + a.T * b.T := rfl

theorem E₁_eq (U : Triple) :
    d.E₁ U = d.metric (d.velocity U) (Xu U) + d.lambda * Data.invF * v := rfl

theorem E₂_eq (U : Triple) :
    d.E₂ U = d.metric (d.velocity U) (Xv U) - d.lambda * Data.invF * u := rfl

/-! ### The axial speed and the potential -/

theorem highOrder_nextQ {q Λ : Poly} {m : ℕ} (hm : 1 ≤ m) (hq : HighOrder 1 (q - 1)) :
    HighOrder 1 (d.nextQ q Λ m - 1) := by
  show HighOrder 1 (q + degreePart _ m - 1)
  rw [add_sub_right_comm]
  exact hq.add ((highOrder_degreePart _ m).of_le hm)

theorem highOrder_sources : ∀ i : ℕ, HighOrder 1 ((d.sources i).1 - 1)
  | 0 => by
    show HighOrder 1 (1 - 1)
    rw [sub_self]; exact HighOrder.zero 1
  | i + 1 => (highOrder_nextQ d) (by omega) (highOrder_sources i)

theorem highOrder_longitudinal : HighOrder 1 (d.longitudinal - 1) :=
  (highOrder_nextQ d) (by norm_num) ((highOrder_sources d) 3)

theorem highOrder_longitudinal_mul {k : ℕ} {P : Poly} (hP : HighOrder k P) :
    HighOrder (k + 1) (d.longitudinal * P - P) := by
  have := (highOrder_longitudinal d).mul hP
  rw [sub_mul, one_mul] at this
  rwa [add_comm] at this

/-- The quadratic part `(h x² + b y²)/2` with `y = z - s x`. -/
def H₂ : Poly :=
  scalar (d.c.h / 2) * u ^ 2 + scalar (d.c.b / 2) * (v - axial d.s * u) ^ 2

theorem highOrder_y : HighOrder 1 (v - axial d.s * u) :=
  highOrder_v.sub (highOrder_u.mul_left _)

theorem highOrder_H₂ : HighOrder 2 (H₂ d) :=
  ((highOrder_u_pow 2).mul_left _).add (by simpa using ((highOrder_y d).pow 2).mul_left _)

theorem highOrder_potential_sub : HighOrder 3 (d.potential - (H₂ d)) := by
  have hy := (highOrder_y d)
  have h3 : ∀ (r : ℝ) (a b : ℕ), a + b = 3 →
      HighOrder 3 (scalar r * u ^ a * (v - axial d.s * u) ^ b) := fun r a b hab => by
    have := ((highOrder_u_pow a).mul_left (scalar r)).mul (hy.pow b)
    rwa [mul_one, hab] at this
  have hsum : HighOrder 3 (∑ m ∈ Finset.Icc 4 5, ∑ i ∈ Finset.range (m + 1),
      scalar (d.c.higher (m - i) i) * u ^ (m - i) * (v - axial d.s * u) ^ i) := by
    refine HighOrder.sum _ fun m hm => HighOrder.sum _ fun i hi => ?_
    rw [Finset.mem_Icc] at hm
    rw [Finset.mem_range] at hi
    exact (((highOrder_u_pow (m - i)).mul_left _).mul (hy.pow i)).of_le (by omega)
  have e : d.potential - (H₂ d) =
      scalar (d.c.a₃ / 6) * u ^ 3 * (v - axial d.s * u) ^ 0 +
      scalar (d.c.d₃ / 2) * u ^ 2 * (v - axial d.s * u) ^ 1 +
      scalar (d.c.e / 2) * u ^ 1 * (v - axial d.s * u) ^ 2 +
      scalar (d.c.j / 6) * u ^ 0 * (v - axial d.s * u) ^ 3 +
      ∑ m ∈ Finset.Icc 4 5, ∑ i ∈ Finset.range (m + 1),
        scalar (d.c.higher (m - i) i) * u ^ (m - i) * (v - axial d.s * u) ^ i := by
    simp only [Data.potential, H₂]
    ring
  rw [e]
  exact ((((h3 _ 3 0 rfl).add (h3 _ 2 1 rfl)).add (h3 _ 1 2 rfl)).add (h3 _ 0 3 rfl)).add hsum

theorem highOrder_potential : HighOrder 2 d.potential := by
  have := (highOrder_H₂ d).add ((highOrder_potential_sub d).of_le (by norm_num))
  rwa [add_sub_cancel] at this

/-! ### Shape of the cumulative displacement -/

/-- `(x, z, 0) + O(2)`, with binormal component of degree at most `k`. -/
structure Shaped (k : ℕ) (U : Triple) : Prop where
  N : HighOrder 2 (U.N - u)
  L : HighOrder 2 (U.L - v)
  T : HighOrder 2 U.T
  low : LowDeg k U.L

theorem triangular_N (m : ℕ) (U : Triple) :
    ∃ P : Poly, (d.triangular m U).N = U.N + scalar (1 / 2) * degreePart P m := ⟨_, rfl⟩

theorem triangular_L (m : ℕ) (U : Triple) :
    ∃ P : Poly, (d.triangular m U).L = U.L - integralV (degreePart P (m - 1)) := ⟨_, rfl⟩

theorem triangular_T (m : ℕ) (U : Triple) :
    ∃ P : Poly, (d.triangular m U).T = U.T - scalar (1 / (m : ℝ)) * degreePart P m := ⟨_, rfl⟩

theorem shaped_triangular {m : ℕ} (hm : 2 ≤ m) {U : Triple} (hU : Shaped (m - 1) U) :
    Shaped m (d.triangular m U) := by
  obtain ⟨PN, hN⟩ := (triangular_N d) m U
  obtain ⟨PL, hL⟩ := (triangular_L d) m U
  obtain ⟨PT, hT⟩ := (triangular_T d) m U
  have hI : HighOrder 2 (integralV (degreePart PL (m - 1))) :=
    (highOrder_integralV (highOrder_degreePart PL (m - 1))).of_le (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hN, add_sub_right_comm]
    exact hU.N.add (((highOrder_degreePart PN m).of_le hm).mul_left _)
  · rw [hL, sub_right_comm]
    exact hU.L.sub hI
  · rw [hT]
    exact hU.T.sub (((highOrder_degreePart PT m).of_le hm).mul_left _)
  · rw [hL]
    have := lowDeg_integralV (lowDeg_degreePart PL (m - 1))
    rw [show m - 1 + 1 = m by omega] at this
    exact (hU.low.mono (by omega)).sub this

theorem shaped_addFree {m : ℕ} (hm : 2 ≤ m) {U : Triple} (hU : Shaped m U) (g : ℝ → ℝ) :
    Shaped m (Data.addFree m U g) := by
  refine ⟨hU.N, ?_, hU.T, hU.low.add (lowDeg_C_mul_X_pow g 0 m)⟩
  show HighOrder 2 (U.L + axial g * u ^ m - v)
  rw [add_sub_right_comm]
  exact hU.L.add (((highOrder_u_pow m).of_le hm).mul_left _)

theorem shaped_shape : ∀ i : ℕ, Shaped (i + 1) (d.shape (i + 1))
  | 0 => by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show HighOrder 2 (u - u); rw [sub_self]; exact HighOrder.zero 2
    · show HighOrder 2 (v - v); rw [sub_self]; exact HighOrder.zero 2
    · exact HighOrder.zero 2
    · exact lowDeg_X 1
  | i + 1 => by
    show Shaped (i + 2) (Data.addFree (i + 2) (d.triangular (i + 2) (d.shape (i + 1))) _)
    exact shaped_addFree (by omega) ((shaped_triangular d) (by omega) (shaped_shape i)) _

theorem shaped_before {m : ℕ} (hm : 2 ≤ m) : Shaped m (d.before m) := by
  have h := (shaped_shape d) (m - 2)
  rw [show m - 2 + 1 = m - 1 by omega] at h
  exact (shaped_triangular d) hm h

/-- `before m` has no pure `xᵐ` binormal monomial. -/
theorem before_L_coeff {m : ℕ} (hm : 2 ≤ m) :
    (d.before m).L.coeff (Finsupp.single 0 m) = 0 := by
  have h := (shaped_shape d) (m - 2)
  rw [show m - 2 + 1 = m - 1 by omega] at h
  obtain ⟨PL, hL⟩ := (triangular_L d) m (d.shape (m - 1))
  show (d.triangular m (d.shape (m - 1))).L.coeff _ = 0
  rw [hL, coeff_sub, h.low _ (by rw [Finsupp.degree_single]; omega),
    coeff_integralV_of_zero (by simp), sub_zero]

/-! ### The first velocity order -/

/-- Constant low coefficients of `v + O(2)` give `D (v + O(2)) = O(2)`. -/
theorem highOrder_D_of_v {P : Poly} (hP : HighOrder 2 (P - v)) : HighOrder 2 (D P) := by
  classical
  refine highOrder_D_of_const fun e he => ?_
  rw [coeff_eq_of_highOrder_sub hP he, v, coeff_X']
  split_ifs
  · exact ⟨1, rfl⟩
  · exact ⟨0, rfl⟩

/-- The degree-one binormal velocity. -/
def ell : Poly :=
  du (H₂ d) + axial (deriv d.s) * u + axial d.L₀ * v + axial (fun l => d.τ l / d.K l) * u

theorem du_v : du v = 0 := by
  simp [du, v]

theorem dv_v : dv v = 1 := by
  simp [dv, v]

theorem dv_u : dv u = 0 := by
  simp [dv, u]

theorem du_u : du u = 1 := by
  simp [du, u]

theorem highOrder_velocity_L {U : Triple} (hN : HighOrder 2 (U.N - u))
    (hL : HighOrder 2 (U.L - v)) : HighOrder 2 ((d.velocity U).L - (ell d)) := by
  have hDL := highOrder_D_of_v hL
  obtain ⟨L', hL'⟩ : ∃ L', U.L = v + L' := ⟨U.L - v, by ring⟩
  obtain ⟨N', hN'⟩ : ∃ N', U.N = u + N' := ⟨U.N - u, by ring⟩
  rw [hL', add_sub_cancel_left] at hL
  rw [hN', add_sub_cancel_left] at hN
  rw [hL'] at hDL
  have hdu : du (v + L') = du L' := by rw [du, map_add, ← du, du_v, zero_add]; rfl
  have hdv : dv (v + L') = 1 + dv L' := by rw [dv, map_add, ← dv, dv_v]; rfl
  have hH : HighOrder 2 d.potential := highOrder_potential d
  have hq : HighOrder 1 (d.longitudinal - 1) := highOrder_longitudinal d
  have hsub : du (d.potential - H₂ d) = du d.potential - du (H₂ d) := map_sub _ _ _
  have e : (d.velocity U).L - ell d =
      d.longitudinal * D (v + L') - dv d.potential * du L' + du (d.potential - H₂ d) +
        (d.longitudinal - 1) * (axial (deriv d.s) * u) +
        (du d.potential + d.longitudinal * (axial (deriv d.s) * u)) * dv L' +
        (d.longitudinal - 1) * (axial d.L₀ * v + axial (fun l => d.τ l / d.K l) * u) +
        d.longitudinal * (axial d.L₀ * L' + axial (fun l => d.τ l / d.K l) * N') := by
    rw [velocity_L, advect_eq, hL', hN', hdu, hdv, ell, hsub]
    ring
  rw [e]
  have h1u : HighOrder 1 (axial (deriv d.s) * u) := highOrder_u.mul_left _
  refine (((((hDL.mul_left _).sub ?_).add ?_).add ?_).add ?_).add ?_ |>.add ?_
  · exact (highOrder_dv hH).mul (highOrder_du hL)
  · exact highOrder_du (highOrder_potential_sub d)
  · exact hq.mul h1u
  · exact ((highOrder_du hH).add (h1u.mul_left _)).mul (highOrder_dv hL)
  · exact hq.mul ((highOrder_v.mul_left _).add (highOrder_u.mul_left _))
  · exact ((hL.mul_left _).add (hN.mul_left _)).mul_left _

/-! ### Adding the free term -/

theorem du_add (a b : Poly) : du (a + b) = du a + du b := map_add _ _ _
theorem du_sub (a b : Poly) : du (a - b) = du a - du b := map_sub _ _ _
theorem dv_add (a b : Poly) : dv (a + b) = dv a + dv b := map_add _ _ _
theorem dv_sub (a b : Poly) : dv (a - b) = dv a - dv b := map_sub _ _ _

theorem addFree_N (m : ℕ) (U : Triple) (f : ℝ → ℝ) : (Data.addFree m U f).N = U.N := rfl
theorem addFree_L (m : ℕ) (U : Triple) (f : ℝ → ℝ) :
    (Data.addFree m U f).L = U.L + axial f * u ^ m := rfl
theorem addFree_T (m : ℕ) (U : Triple) (f : ℝ → ℝ) : (Data.addFree m U f).T = U.T := rfl

theorem Xu_N (U : Triple) : (Xu U).N = du U.N := rfl
theorem Xu_L (U : Triple) : (Xu U).L = du U.L := rfl
theorem Xu_T (U : Triple) : (Xu U).T = du U.T := rfl
theorem Xv_N (U : Triple) : (Xv U).N = dv U.N := rfl
theorem Xv_L (U : Triple) : (Xv U).L = dv U.L := rfl
theorem Xv_T (U : Triple) : (Xv U).T = dv U.T := rfl

theorem dv_free (f : ℝ → ℝ) (m : ℕ) : dv (axial f * u ^ m) = 0 := by
  simp [dv, axial, u, Derivation.leibniz, Derivation.leibniz_pow]

theorem coeff_free (f : ℝ → ℝ) (m : ℕ) (e : Fin 2 →₀ ℕ) :
    (axial f * u ^ m).coeff e = if Finsupp.single 0 m = e then f else 0 := by
  classical
  rw [axial, u, X_pow_eq_monomial, C_mul_monomial, coeff_monomial, mul_one]

theorem D_free (f : ℝ → ℝ) (m : ℕ) : D (axial f * u ^ m) = axial (deriv f) * u ^ m := by
  classical
  ext e : 1
  rw [coeff_D, coeff_free, coeff_free]
  split_ifs
  · rfl
  · exact deriv_const' (0 : ℝ)

theorem highOrder_free (f : ℝ → ℝ) (m : ℕ) : HighOrder m (axial f * u ^ m) :=
  (highOrder_u_pow m).mul_left _

theorem D_before_add {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    D ((d.before m).L + axial f * u ^ m) = D (d.before m).L + axial (deriv f) * u ^ m := by
  classical
  rw [D_add_of_disjoint, D_free]
  intro e
  by_cases h : Finsupp.single 0 m = e
  · left; rw [← h]; exact before_L_coeff d hm
  · right; rw [coeff_free, if_neg h]

variable {d}

/-- The binormal velocity change of `f xᵐ`. -/
def deltaL (d : Data) (f : ℝ → ℝ) (m : ℕ) : Poly :=
  d.longitudinal * (axial (deriv f) * u ^ m) - dv d.potential * du (axial f * u ^ m) +
    d.longitudinal * (axial d.L₀ * (axial f * u ^ m))

theorem velocity_addFree_N (m : ℕ) (U : Triple) (f : ℝ → ℝ) :
    (d.velocity (Data.addFree m U f)).N =
      (d.velocity U).N - d.longitudinal * (axial d.K * axial d.τ * (axial f * u ^ m)) := by
  rw [velocity_N, velocity_N, addFree_N, addFree_L, addFree_T]
  ring

theorem velocity_addFree_L {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    (d.velocity (Data.addFree m (d.before m) f)).L =
      (d.velocity (d.before m)).L + deltaL d f m := by
  rw [velocity_L, velocity_L, advect_eq, advect_eq, addFree_N, addFree_L, D_before_add d hm,
    du_add, dv_add, dv_free, deltaL]
  ring

theorem velocity_addFree_T (m : ℕ) (U : Triple) (f : ℝ → ℝ) :
    (d.velocity (Data.addFree m U f)).T = (d.velocity U).T := rfl

/-- Degree-`m` part of the change of `E₁`. -/
def A₁ (d : Data) (f : ℝ → ℝ) (m : ℕ) : Poly :=
  axial (fun l => (d.K l)⁻¹) * (-(axial d.K * axial d.τ * (axial f * u ^ m))) +
    axial d.K * ell d * du (axial f * u ^ m)

/-- Degree-`m` part of the change of `E₂`. -/
def A₂ (d : Data) (f : ℝ → ℝ) (m : ℕ) : Poly :=
  axial d.K * (axial (deriv f) * u ^ m - dv (H₂ d) * du (axial f * u ^ m) +
    axial d.L₀ * (axial f * u ^ m))

theorem highOrder_deltaL {m : ℕ} (hm : 1 ≤ m) (f : ℝ → ℝ) : HighOrder m (deltaL d f m) := by
  have hδ := highOrder_free f m
  have hdδ : HighOrder (m - 1) (du (axial f * u ^ m)) :=
    highOrder_du (by rwa [Nat.sub_add_cancel hm])
  refine ((((highOrder_free _ m).mul_left _).sub ?_).add ((hδ.mul_left _).mul_left _))
  exact ((highOrder_dv (highOrder_potential d)).mul hdδ).of_le (by omega)

theorem E₁_change {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    HighOrder (m + 1) (d.E₁ (Data.addFree m (d.before m) f) - d.E₁ (d.before m) - A₁ d f m) := by
  have hU := shaped_before d hm
  have hδ : HighOrder m (axial f * u ^ m) := highOrder_free f m
  have hdδ : HighOrder (m - 1) (du (axial f * u ^ m)) :=
    highOrder_du (by rwa [Nat.sub_add_cancel (by omega)])
  have hdN : HighOrder 1 (du (d.before m).N - 1) := by
    have := highOrder_du hU.N
    rwa [du_sub, du_u] at this
  have hdL : HighOrder 1 (du (d.before m).L) := by
    have := highOrder_du hU.L
    rwa [du_sub, du_v, sub_zero] at this
  have hq := highOrder_longitudinal d
  have e : d.E₁ (Data.addFree m (d.before m) f) - d.E₁ (d.before m) - A₁ d f m =
      axial (fun l => (d.K l)⁻¹) * (axial d.K * axial d.τ * (axial f * u ^ m)) *
          (-((d.longitudinal - 1) * du (d.before m).N) - (du (d.before m).N - 1)) +
        axial d.K * ((d.velocity (d.before m)).L - ell d) * du (axial f * u ^ m) +
        axial d.K * deltaL d f m * (du (d.before m).L + du (axial f * u ^ m)) := by
    rw [E₁_eq, E₁_eq, metric_eq, metric_eq, velocity_addFree_N, velocity_addFree_L hm,
      velocity_addFree_T, A₁, Xu_N, Xu_L, Xu_T, Xu_N, Xu_L, Xu_T, addFree_N, addFree_L,
      addFree_T, du_add]
    ring
  rw [e]
  refine ((?_ : HighOrder (m + 1) _).add ?_).add ?_
  · have h1 : HighOrder 1 (-((d.longitudinal - 1) * du (d.before m).N) -
        (du (d.before m).N - 1)) :=
      (hq.mul_right _).neg.sub hdN
    exact ((hδ.mul_left _).mul_left _).mul h1
  · exact (((highOrder_velocity_L d hU.N hU.L).mul_left _).mul hdδ).of_le (by omega)
  · exact (((highOrder_deltaL (by omega) f).mul_left _).mul
      (hdL.add (hdδ.of_le (by omega)))).of_le (by omega)

theorem E₂_change {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    HighOrder (m + 1) (d.E₂ (Data.addFree m (d.before m) f) - d.E₂ (d.before m) - A₂ d f m) := by
  have hU := shaped_before d hm
  have hδ : HighOrder m (axial f * u ^ m) := highOrder_free f m
  have hdδ : HighOrder (m - 1) (du (axial f * u ^ m)) :=
    highOrder_du (by rwa [Nat.sub_add_cancel (by omega)])
  have hvN : HighOrder 1 (dv (d.before m).N) := by
    have := highOrder_dv hU.N
    rwa [dv_sub, dv_u, sub_zero] at this
  have hvL : HighOrder 1 (dv (d.before m).L - 1) := by
    have := highOrder_dv hU.L
    rwa [dv_sub, dv_v] at this
  have hq := highOrder_longitudinal d
  have e : d.E₂ (Data.addFree m (d.before m) f) - d.E₂ (d.before m) - A₂ d f m =
      -(axial (fun l => (d.K l)⁻¹) * (d.longitudinal * (axial d.K * axial d.τ * (axial f * u ^ m))) *
          dv (d.before m).N) +
        axial d.K * (deltaL d f m * (dv (d.before m).L - 1) +
          ((d.longitudinal - 1) * (axial (deriv f) * u ^ m) -
            dv (d.potential - H₂ d) * du (axial f * u ^ m) +
            (d.longitudinal - 1) * (axial d.L₀ * (axial f * u ^ m)))) := by
    rw [E₂_eq, E₂_eq, metric_eq, metric_eq, velocity_addFree_N, velocity_addFree_L hm,
      velocity_addFree_T, A₂, dv_sub, deltaL, Xv_N, Xv_L, Xv_T, Xv_N, Xv_L, Xv_T, addFree_N,
      addFree_L, addFree_T, dv_add, dv_free]
    ring
  rw [e]
  refine (?_ : HighOrder (m + 1) _).neg.add ?_
  · exact (((hδ.mul_left _).mul_left _).mul_left _).mul hvN
  · refine ((((highOrder_deltaL (by omega) f).mul hvL).add ?_)).mul_left _
    refine (((hq.mul (highOrder_free _ m)).of_le (by omega)).sub ?_).add
      ((hq.mul (hδ.mul_left _)).of_le (by omega))
    exact ((highOrder_dv (highOrder_potential_sub d)).mul hdδ).of_le (by omega)

/-! ### The exact curl of the degree-`m` change -/

theorem du_mul (a b : Poly) : du (a * b) = du a * b + a * du b := by
  simp only [du, Derivation.leibniz, smul_eq_mul]; ring
theorem dv_mul (a b : Poly) : dv (a * b) = dv a * b + a * dv b := by
  simp only [dv, Derivation.leibniz, smul_eq_mul]; ring
theorem du_neg (a : Poly) : du (-a) = -du a := map_neg _ _
theorem dv_neg (a : Poly) : dv (-a) = -dv a := map_neg _ _
theorem du_pow (a : Poly) (n : ℕ) : du (a ^ n) = (n : Poly) * a ^ (n - 1) * du a := by
  simp only [du, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; ring
theorem dv_pow (a : Poly) (n : ℕ) : dv (a ^ n) = (n : Poly) * a ^ (n - 1) * dv a := by
  simp only [dv, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul]; ring
theorem du_axial (c : ℝ → ℝ) : du (axial c) = 0 := pderiv_C
theorem dv_axial (c : ℝ → ℝ) : dv (axial c) = 0 := pderiv_C
theorem du_scalar (r : ℝ) : du (scalar r) = 0 := pderiv_C
theorem dv_scalar (r : ℝ) : dv (scalar r) = 0 := pderiv_C

theorem scalar_mul (a b : ℝ) : scalar (a * b) = scalar a * scalar b := by
  simp only [scalar, axial, ← map_mul]; rfl
theorem scalar_add (a b : ℝ) : scalar (a + b) = scalar a + scalar b := by
  simp only [scalar, axial, ← map_add]; rfl
theorem scalar_sub (a b : ℝ) : scalar (a - b) = scalar a - scalar b := by
  simp only [scalar, axial, ← map_sub]; rfl
theorem scalar_natCast (n : ℕ) : scalar (n : ℝ) = (n : Poly) := by
  rw [← map_natCast (C : (ℝ → ℝ) →+* Poly) n]; rfl
theorem scalar_one : scalar 1 = 1 := by
  rw [scalar, axial, ← map_one (C : (ℝ → ℝ) →+* Poly)]; rfl

theorem du_one : du 1 = 0 := Derivation.map_one_eq_zero _
theorem dv_one : dv 1 = 0 := Derivation.map_one_eq_zero _
theorem du_zero : du 0 = 0 := map_zero _
theorem dv_zero : dv 0 = 0 := map_zero _
theorem du_natCast (k : ℕ) : du (k : Poly) = 0 := by
  rw [← map_natCast (C : (ℝ → ℝ) →+* Poly) k]; exact pderiv_C
theorem dv_natCast (k : ℕ) : dv (k : Poly) = 0 := by
  rw [← map_natCast (C : (ℝ → ℝ) →+* Poly) k]; exact pderiv_C
theorem scalar_two : scalar 2 = (2 : Poly) := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, scalar_natCast]; norm_num

theorem increment_eq (m : ℕ) (f : ℝ → ℝ) : d.increment m f =
    scalar (m : ℝ) * axial d.K * (axial (deriv f) + (scalar (m : ℝ) + 1) * scalar d.c.b *
      axial d.s * axial f) * u ^ (m - 1) -
    scalar (m : ℝ) * (scalar (m : ℝ) - 1) * scalar d.c.b * axial d.K * axial f *
      u ^ (m - 2) * v := by
  have h1 : axial (fun l => (m : ℝ) * d.K l * (deriv f l - ((m : ℝ) + 1) * d.X l * f l)) =
      scalar (m : ℝ) * axial d.K * (axial (deriv f) + (scalar (m : ℝ) + 1) * scalar d.c.b *
        axial d.s * axial f) := by
    rw [← scalar_one, ← scalar_add]
    simp only [scalar, axial, ← map_mul, ← map_add]
    congr 1; funext l; simp only [Data.X, Pi.mul_apply, Pi.add_apply]; ring
  have h2 : axial (fun l => (m : ℝ) * ((m : ℝ) - 1) * d.c.b * d.K l * f l) =
      scalar (m : ℝ) * (scalar (m : ℝ) - 1) * scalar d.c.b * axial d.K * axial f := by
    rw [← scalar_one, ← scalar_sub]
    simp only [scalar, axial, ← map_mul]
    congr 1
  simp only [Data.increment]
  rw [h1, h2]

theorem dv_H₂ : dv (H₂ d) = scalar d.c.b * (v - axial d.s * u) := by
  have h : scalar d.c.b = scalar (d.c.b / 2) * 2 := by
    rw [← scalar_two, ← scalar_mul]; norm_num
  simp only [H₂, dv_add, dv_mul, dv_pow, dv_sub, dv_scalar, dv_axial, dv_u, dv_v]
  rw [h]; push_cast; ring

theorem du_dv_H₂ : du (dv (H₂ d)) = -(scalar d.c.b * axial d.s) := by
  rw [dv_H₂]
  simp only [du_mul, du_sub, du_scalar, du_axial, du_u, du_v]
  ring

theorem dv_ell : dv (ell d) = -(scalar d.c.b * axial d.s) + axial d.L₀ := by
  have hc : dv (du (H₂ d)) = du (dv (H₂ d)) := pderiv_comm 1 0 _
  rw [ell]
  simp only [dv_add, dv_mul, dv_axial, dv_u, dv_v]
  rw [hc, du_dv_H₂]
  ring

theorem curl_A {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) :
    du (A₂ d f m) - dv (A₁ d f m) = d.increment m f := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  rw [A₁, A₂, increment_eq]
  simp only [du_add, du_sub, du_mul, du_neg, du_pow, du_u, du_v, du_axial, du_scalar, du_one,
    du_zero, du_natCast, dv_add, dv_sub, dv_mul, dv_neg, dv_pow, dv_u, dv_v, dv_axial, dv_scalar,
    dv_one, dv_zero, dv_natCast, dv_ell, du_dv_H₂, dv_H₂]
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega,
    show n + 1 - 1 = n by omega, scalar_natCast]
  push_cast
  ring

/-- The free change of the curl columns, for every `m ≥ 2`. -/
theorem change_coeff {m : ℕ} (hm : 2 ≤ m) (f : ℝ → ℝ) {i : ℕ} (hi : i < m) (l : ℝ) :
    coeff (d.residual (Data.addFree m (d.before m) f) m) (m - 1 - i) i l =
      d.initial m i l + coeff (d.increment m f) (m - 1 - i) i l := by
  have he : (Finsupp.single (0 : Fin 2) (m - 1 - i) + Finsupp.single 1 i).degree = m - 1 := by
    rw [degree_single_add_single]; omega
  have key : HighOrder m
      ((du (d.E₂ (Data.addFree m (d.before m) f)) - dv (d.E₁ (Data.addFree m (d.before m) f))) -
        (du (d.E₂ (d.before m)) - dv (d.E₁ (d.before m))) - d.increment m f) := by
    have e : (du (d.E₂ (Data.addFree m (d.before m) f)) -
        dv (d.E₁ (Data.addFree m (d.before m) f))) -
        (du (d.E₂ (d.before m)) - dv (d.E₁ (d.before m))) - d.increment m f =
        du (d.E₂ (Data.addFree m (d.before m) f) - d.E₂ (d.before m) - A₂ d f m) -
          dv (d.E₁ (Data.addFree m (d.before m) f) - d.E₁ (d.before m) - A₁ d f m) := by
      rw [← curl_A hm f]
      simp only [du_sub, dv_sub]
      ring
    rw [e]
    refine (highOrder_du ?_).sub (highOrder_dv ?_)
    · exact E₂_change hm f
    · exact E₁_change hm f
  have h := key _ (show _ < m by rw [he]; omega)
  simp only [coeff_sub] at h
  unfold Data.initial
  simp only [Pressure.coeff, Data.residual]
  rw [coeff_degreePart_of_degree he, coeff_degreePart_of_degree he]
  have h' := congrFun h l
  simp only [Pi.sub_apply, Pi.zero_apply] at h'
  simp only [coeff_sub, Pi.sub_apply]
  linarith

end

end QS.RankDisk
