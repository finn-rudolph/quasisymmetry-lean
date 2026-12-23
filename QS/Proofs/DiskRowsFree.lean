module

public import QS.Proofs.DiskRowsOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The free binormal change. Curl first, then extract degree m−1. This works even
for nonsmooth coefficient functions since the new monomial has disjoint support. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

theorem const_order {P Q : Poly} (h : coeff P 0 0 = coeff Q 0 0) :
    HighOrder 1 (P - Q) := by
  apply highOrder_of_cf
  intro i j hij
  obtain rfl : i = 0 := by omega
  obtain rfl : j = 0 := by omega
  rw [cf_sub, h, sub_self]

theorem cf_speed (r : PressureProfiles) :
    coeff (speed r) 0 0 = (fun _ => r.n) := by
  rw [cf_eq_of_highOrder (speed_order r) (by decide), cf_scalar, ite_eq_left ⟨rfl,rfl⟩]

theorem cf_N01 {d : PressureData} {X : Triple} (h : Close 2 (leading d) X) :
    coeff X.N 0 1 = 0 := by
  rw [cf_eq_of_highOrder h.N (by decide), leading]
  simp [cf_axial_mul, cf_u]

theorem cf_L01 {d : PressureData} {X : Triple} (h : Close 2 (leading d) X) :
    coeff X.L 0 1 = d.k := by
  rw [cf_eq_of_highOrder h.L (by decide), leading]
  simp [cf_axial_mul, cf_add, cf_u, cf_v]

theorem cf_L10 {d : PressureData} {X : Triple} (h : Close 2 (leading d) X) :
    coeff X.L 1 0 = d.k * d.σ := by
  rw [cf_eq_of_highOrder h.L (by decide), leading]
  simp [cf_axial_mul, cf_add, cf_u, cf_v]

theorem cf_rot01 (P : Poly) : coeff (R P) 0 1 = -coeff P 1 0 := by
  rw [R, cf_sub, cf_u_mul_zero, cf_v_mul_succ, cf_du_10, zero_sub]

theorem cf_rot10 (P : Poly) : coeff (R P) 1 0 = coeff P 0 1 := by
  rw [R, cf_sub, cf_u_mul_succ, cf_v_mul_zero, cf_dv_01, sub_zero]

theorem cf_rot00 (P : Poly) : coeff (R P) 0 0 = 0 := by
  rw [R, cf_sub, cf_u_mul_zero, cf_v_mul_zero, sub_zero]

theorem cf_WL01 {d : PressureData} {X : Triple} (h : Close 2 (leading d) X) :
    coeff (W d X).L 0 1 = deriv d.k - (fun _ => d.profiles.n) * (d.k * d.σ) := by
  change coeff (D X.L + axial d.τ * X.N + speed d.profiles * R X.L) 0 1 = _
  rw [cf_add, cf_add, cf_axial_mul, cf_N01 h, cf_D, cf_L01 h, cf_mul_01,
    cf_rot00, cf_rot01, cf_L10 h, cf_speed]
  ring

def skew (A P : Poly) := du A * dv P - dv A * du P

theorem curl_eq (d : PressureData) (X : Triple) :
    du (Pv d X) - dv (Pu d X) =
      skew (W d X).N X.N + skew (W d X).L X.L + skew (W d X).T X.T -
      (du (density d.profiles * (v * radial d + u * angular d.profiles)) -
       dv (density d.profiles * (u * radial d - v * angular d.profiles))) := by
  simp only [Pu, Pv, dot, Xu, Xv, skew, du_mul, dv_mul, du_add, du_sub, dv_add, dv_sub,
    du_dv_comm]
  ring

def delta (d : PressureData) (m : ℕ) (f : ℝ → ℝ) : Poly :=
  axial (deriv f) * u ^ m - scalar d.profiles.n * v * du (axial f * u ^ m)

theorem delta_order (d : PressureData) (m : ℕ) (f : ℝ → ℝ) :
    HighOrder m (delta d m f) := by
  cases m with
  | zero => exact HighOrder.zero_left _
  | succ j =>
    exact (highOrder_free _ _).sub ((highOrder_v.mul_left _).mul_of_le
      (highOrder_du (highOrder_free _ _)) (by omega))

variable {d : PressureData} {X : Triple} {m : ℕ}

theorem trial_N (d : PressureData) (X : Triple) (m : ℕ) (f : ℝ → ℝ) :
    (W d (trial X m f)).N = (W d X).N - axial d.τ * (axial f * u ^ m) := by
  simp only [W, Xl, trial]; ring

theorem trial_L (hm : 2 ≤ m) (h0 : coeff X.L m 0 = 0) (f : ℝ → ℝ) :
    HighOrder (m+1) ((W d (trial X m f)).L - (W d X).L - delta d m f) := by
  have hD : D (X.L + axial f * u^m) = D X.L + axial (deriv f) * u^m := by
    rw [D_add_of_disjoint, D_free]
    intro e
    by_cases he : Finsupp.single 0 m = e
    · left; rw [← he]; simpa [coeff] using h0
    · right; rw [coeff_free, ite_eq_right he]
  have eq : (W d (trial X m f)).L - (W d X).L - delta d m f =
      -((speed d.profiles - scalar d.profiles.n) * (v * du (axial f * u^m))) := by
    simp only [W, Xl, trial, delta, R, hD, du_add, dv_add, dv_free]; ring
  rw [eq]
  have hd : HighOrder (m-1) (du (axial f * u^m)) :=
    highOrder_du (by rw [Nat.sub_add_cancel (by omega)]; exact highOrder_free _ _)
  exact ((speed_order _).mul_of_le (highOrder_v.mul hd) (by omega)).neg

theorem trial_skew_N (hm : 2 ≤ m) (hx : Close 2 (leading d) X) (f : ℝ → ℝ) :
    HighOrder m (skew (W d (trial X m f)).N (trial X m f).N - skew (W d X).N X.N) := by
  have hv : HighOrder 1 (dv X.N) := by
    have h := const_order (P := dv X.N) (Q := 0) (by rw [cf_dv_01, cf_N01 hx, cf_zero])
    simpa using h
  have hd : HighOrder (m-1) (du (axial f * u^m)) :=
    highOrder_du (by rw [Nat.sub_add_cancel (by omega)]; exact highOrder_free _ _)
  have eq : skew (W d (trial X m f)).N (trial X m f).N - skew (W d X).N X.N =
      -(axial d.τ * du (axial f * u^m) * dv X.N) := by
    rw [trial_N]; simp only [skew, trial, du_sub, dv_sub, du_mul, dv_mul, du_axial,
      dv_axial, dv_pow, dv_u]; ring
  rw [eq]; exact ((hd.mul_left _).mul_of_le hv (by omega)).neg

def variation (d : PressureData) (m : ℕ) (f : ℝ → ℝ) : Poly :=
  du (delta d m f) * axial d.k - dv (delta d m f) * (axial d.k * axial d.σ) -
    (axial (deriv d.k) - scalar d.profiles.n * (axial d.k * axial d.σ)) * du (axial f * u^m)

theorem trial_skew_L (hm : 2 ≤ m) (hx : Close 2 (leading d) X)
    (h0 : coeff X.L m 0 = 0) (f : ℝ → ℝ) :
    HighOrder m (skew (W d (trial X m f)).L (trial X m f).L - skew (W d X).L X.L -
      variation d m f) := by
  have hv := const_order (P := dv X.L) (Q := axial d.k)
    (by rw [cf_dv_01, cf_L01 hx]; simp [cf_axial])
  have hu := const_order (P := du X.L) (Q := axial d.k * axial d.σ)
    (by rw [cf_du_10, cf_L10 hx]; simp [cf_axial_mul, cf_axial])
  have hw := const_order (P := dv (W d (trial X m f)).L)
    (Q := axial (deriv d.k) - scalar d.profiles.n * (axial d.k * axial d.σ))
    (by rw [cf_dv_01, cf_WL01 (hx.trans ((trial_close _ _ _).of_le hm))]
        simp [cf_sub, cf_scalar_mul, cf_axial_mul, cf_axial])
  have hd := trial_L (d := d) hm h0 f
  have hh : HighOrder (m-1) (du (axial f * u^m)) :=
    highOrder_du (by rw [Nat.sub_add_cancel (by omega)]; exact highOrder_free _ _)
  have hδ : HighOrder (m-1+1) (delta d m f) := by
    rw [Nat.sub_add_cancel (by omega)]; exact delta_order _ _ _
  have h := ((((highOrder_du hd).mul_right (dv X.L)).sub
    ((highOrder_dv hd).mul_right (du X.L))).add
    ((highOrder_du hδ).mul_of_le hv (by omega))).sub
    ((highOrder_dv hδ).mul_of_le hu (by omega)) |>.sub (hw.mul_of_le hh (by omega))
  have e : ∀ A B : Poly, skew A (X.L + axial f * u^m) - skew B X.L - variation d m f =
      du (A - B - delta d m f) * dv X.L - dv (A - B - delta d m f) * du X.L +
      du (delta d m f) * (dv X.L - axial d.k) -
      dv (delta d m f) * (du X.L - axial d.k * axial d.σ) -
      (dv A - (axial (deriv d.k) - scalar d.profiles.n * (axial d.k * axial d.σ))) *
        du (axial f * u^m) := by
    intros; simp only [skew, variation, du_add, dv_add, du_sub, dv_sub, dv_free]; ring
  rw [← e] at h
  exact h

theorem trial_curl (hm : 2 ≤ m) (hx : Close 2 (leading d) X)
    (h0 : coeff X.L m 0 = 0) (f : ℝ → ℝ) :
    HighOrder m ((du (Pv d (trial X m f)) - dv (Pu d (trial X m f))) -
     (du (Pv d X) - dv (Pu d X) + variation d m f)) := by
  rw [curl_eq, curl_eq]
  have h := (trial_skew_N hm hx f).add (trial_skew_L hm hx h0 f)
  convert h using 1
  have t : (W d (trial X m f)).T = (W d X).T := rfl
  rw [t, show (trial X m f).T = X.T from rfl]
  ring

end

end QS.DiskRows
