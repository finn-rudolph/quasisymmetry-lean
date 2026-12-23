module

public import QS.Proofs.DiskRadialCalc
public import QS.Proofs.DiskRowsMean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-! A centered smooth scalar is an angular derivative. This generalizes the
rotation-integral argument for particular_angular in QS.Proofs.DiskRadialSplit. -/

namespace QS.DiskRows

open Pressure RankDisk Real DiskRadial
open scoped ContDiff

noncomputable section

open BoozerDisk (ψ turn mean)

def rotPrim (f : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) :=
  (∫ t in (0 : ℝ)..2 * π, t * f (y.1, turn t y.2)) / (2 * π)

variable {d : BoozerDisk} {f : ℝ × ℝ × ℝ → ℝ}

theorem prim_smooth (hf : ContDiffOn ℝ ∞ f d.domain) :
    ContDiffOn ℝ ∞ (rotPrim f) d.domain := by
  rw [domain_eq] at hf ⊢
  exact (contDiffOn_rotIntegral hf (k := fun t => t) contDiff_id 0 (2*π)).div_const _

theorem prim_rot (hf : ContDiffOn ℝ ∞ f d.domain) (hm : ∀ x ∈ d.domain, mean f x = 0)
    (x : ℝ × ℝ × ℝ) (hx : x ∈ d.domain) : BoozerDisk.R (rotPrim f) x = f x := by
  obtain ⟨l,z⟩ := x
  have hz : ψ z < d.δ := mem_domain.mp hx
  have hp := prim_smooth hf
  rw [domain_eq] at hp hf
  set g : ℝ → ℝ := fun τ => f (l, turn τ z) with hg
  have hgc : Continuous g := continuous_circle hf.continuousOn l hz
  have hgp : Function.Periodic g (2 * π) := by
    intro τ; simp only [hg, (turn_periodic z) τ]
  have hg0 : ∫ τ in (0 : ℝ)..2 * π, g τ = 0 := by
    simp only [hg]
    rw [integral_circle_eq_mean,hm _ hx]; ring
  have hkc : Continuous (fun τ => τ * g τ) := continuous_id.mul hgc
  -- the rotation integral as a difference of primitives
  have hΦ : ∀ s : ℝ, (∫ t in (0 : ℝ)..2 * π, t * g (t + s)) =
      (∫ τ in (0 : ℝ)..s + 2 * π, τ * g τ) - ∫ τ in (0 : ℝ)..s, τ * g τ := by
    intro s
    have e1 := intervalIntegral.integral_comp_add_right (a := 0) (b := 2 * π)
      (fun τ => (τ - s) * g τ) s
    simp only [add_sub_cancel_right, zero_add] at e1
    rw [e1, add_comm (2 * π) s]
    have e2 : ∀ τ : ℝ, (τ - s) * g τ = τ * g τ - s * g τ := fun τ => by ring
    simp_rw [e2]
    rw [intervalIntegral.integral_sub (hkc.intervalIntegrable _ _)
        ((show Continuous (fun τ => s * g τ) from continuous_const.mul hgc).intervalIntegrable
          _ _),
      intervalIntegral.integral_const_mul, hgp.intervalIntegral_add_eq s 0, zero_add, hg0,
      mul_zero, sub_zero,
      intervalIntegral.integral_interval_sub_left (hkc.intervalIntegrable _ _)
        (hkc.intervalIntegrable _ _)]
  have hder : HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..2 * π, t * g (t + s))
      ((0 + 2 * π) * g (0 + 2 * π) * 1 - 0 * g 0) 0 := by
    simp_rw [hΦ]
    have h1 : HasDerivAt (fun s : ℝ => ∫ τ in (0 : ℝ)..s + 2 * π, τ * g τ)
        ((0 + 2 * π) * g (0 + 2 * π) * 1) 0 := by
      have hin : HasDerivAt (fun s : ℝ => s + 2 * π) 1 0 := (hasDerivAt_id 0).add_const _
      exact (hkc.integral_hasStrictDerivAt 0 (0 + 2 * π)).hasDerivAt.comp 0 hin
    exact h1.sub (hkc.integral_hasStrictDerivAt 0 0).hasDerivAt
  have he : (fun s : ℝ => rotPrim f (l,turn s z)) =
      fun s => (∫ t in (0 : ℝ)..2 * π, t * g (t + s)) / (2 * π) := by
    simp only [rotPrim,hg,turn_turn]
  have hd := hasDerivAt_rot (l := l) (z := z) (σ := 0)
    (differentiableAt_of_tube hp (by simp only [ψ_turn]; exact hz))
  rw [he,turn_zero] at hd
  have h := hd.unique (hder.div_const (2*π))
  rw [h,show g (0 + 2 * π) = g 0 from hgp 0,show g 0 = f (l,z) by simp [hg,turn_zero]]
  have hπ := Real.pi_pos
  field_simp
  ring

end

end QS.DiskRows

/-! The angular inverse on the image of R in degrees one through four.
Each test uses the two shifts of cf_rot, independently of any equilibrium. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

theorem rot_part (P : Poly) (m : ℕ) : R (degreePart P m) = degreePart (R P) m := by
  apply poly_ext
  intro i j
  rw [cf_rot,cf_degreePart,cf_degreePart,cf_degreePart,cf_rot]
  split_ifs <;> first | omega | rfl | simp

def back (P : Poly) : Poly :=
  -degreePart P 1 - scalar (1/4)*degreePart P 2 -
    scalar (1/9)*(10*degreePart P 3 + degreePart (R (R P)) 3) -
    scalar (1/64)*(20*degreePart P 4 + degreePart (R (R P)) 4)

theorem angular_eq (P : Poly) : angularInverse P = back (R P) := by
  simp only [angularInverse,back,rot_part]

theorem back_congr {P Q : Poly} (h : HighOrder 5 (P-Q)) : back P = back Q := by
  have hr : HighOrder 5 (R (R P) - R (R Q)) := by
    rw [←rot_sub,←rot_sub]; exact rot_order (rot_order h)
  rw [back,back,
    degreePart_eq_of_highOrder (m := 1) (h.of_le (by decide)),
    degreePart_eq_of_highOrder (m := 2) (h.of_le (by decide)),
    degreePart_eq_of_highOrder (m := 3) (h.of_le (by decide)),
    degreePart_eq_of_highOrder (m := 4) h,
    degreePart_eq_of_highOrder (m := 3) (hr.of_le (by decide)),
    degreePart_eq_of_highOrder (m := 4) hr]

theorem cf_back (P : Poly) (i j : ℕ) (l : ℝ) :
    coeff (back P) i j l =
      -(if i+j=1 then coeff P i j l else 0) -
      (1/4)*(if i+j=2 then coeff P i j l else 0) -
      (1/9)*(10*(if i+j=3 then coeff P i j l else 0) +
        (if i+j=3 then coeff (R (R P)) i j l else 0)) -
      (1/64)*(20*(if i+j=4 then coeff P i j l else 0) +
        (if i+j=4 then coeff (R (R P)) i j l else 0)) := by
  have h10 : (10:Poly) = scalar 10 := by rw [scalar_eq_ringHom,map_ofNat]
  have h20 : (20:Poly) = scalar 20 := by rw [scalar_eq_ringHom,map_ofNat]
  simp only [back,h10,h20,cf_sub,cf_add,cf_neg,cf_scalar_mul,cf_degreePart,
    Pi.add_apply,Pi.neg_apply,Pi.sub_apply,Pi.mul_apply,ite_apply,Pi.zero_apply]


private theorem back0 (P : Poly) {j : ℕ} (hj : j ≤ 4) (l : ℝ) :
    coeff (back (R (R (R P)))) 0 j l = coeff (R P) 0 j l := by
  rw [cf_back]
  interval_cases j <;> norm_num [cf_rot] <;> ring

private theorem back1 (P : Poly) {j : ℕ} (hj : j ≤ 3) (l : ℝ) :
    coeff (back (R (R (R P)))) 1 j l = coeff (R P) 1 j l := by
  rw [cf_back]
  interval_cases j <;> norm_num [cf_rot] <;> ring

private theorem back2 (P : Poly) {j : ℕ} (hj : j ≤ 2) (l : ℝ) :
    coeff (back (R (R (R P)))) 2 j l = coeff (R P) 2 j l := by
  rw [cf_back]
  interval_cases j <;> norm_num [cf_rot] <;> ring

private theorem back3 (P : Poly) {j : ℕ} (hj : j ≤ 1) (l : ℝ) :
    coeff (back (R (R (R P)))) 3 j l = coeff (R P) 3 j l := by
  rw [cf_back]
  interval_cases j <;> norm_num [cf_rot] <;> ring

private theorem back4 (P : Poly) {j : ℕ} (hj : j ≤ 0) (l : ℝ) :
    coeff (back (R (R (R P)))) 4 j l = coeff (R P) 4 j l := by
  rw [cf_back]
  obtain rfl : j = 0 := by omega
  norm_num [cf_rot]
  ring

theorem back_inverse (P : Poly) :
    HighOrder 5 (back (R (R (R P))) - R P) := by
  refine highOrder_of_cf fun i j hij => ?_
  rw [cf_sub, sub_eq_zero]
  funext l
  have hi : i ≤ 4 := by omega
  interval_cases i
  · exact back0 _ (by omega) _
  · exact back1 _ (by omega) _
  · exact back2 _ (by omega) _
  · exact back3 _ (by omega) _
  · exact back4 _ (by omega) _

end

end QS.DiskRows

/-! The degree-four particular solution. Centering writes the solution itself as
an angular derivative. Both the mean terms and the shear correction are retained. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

theorem rot_add (P Q : Poly) : R (P+Q) = R P + R Q := by
  simp only [R,du_add,dv_add]; ring

theorem rot_scalar (x : ℝ) : R (scalar x) = 0 := by simp [R,du_scalar,dv_scalar]
theorem rot_axial (x : ℝ → ℝ) : R (axial x) = 0 := by simp [R,du_axial,dv_axial]
theorem rot_q : R q = 0 := by
  simp only [R,q,du_add,dv_add,du_pow,dv_pow,du_u,du_v,dv_u,dv_v]; ring

theorem rot_forcing (r : PressureProfiles) (a b c : ℝ) (S : Poly) :
    R (forcing r a b c S) = pressureSlope r * R S := by
  simp only [forcing,pressureSlope,rot_add,rot_mul,rot_scalar,rot_q]
  ring

def rhs (r : PressureProfiles) := pressureSlope r *
  (density r - 1 - mean₂ (density r) * q - mean₄ (density r) * q^2)

theorem rot_rhs (r : PressureProfiles) :
    R (rhs r) = pressureSlope r * R (density r) := by
  have hs : R (pressureSlope r) = 0 := by
    simp [pressureSlope,sq,rot_add,rot_mul,rot_q,rot_scalar]
  have hm : R (mean₂ (density r)) = 0 := by simp [mean₂,rot_mul,rot_scalar,rot_axial]
  have ht : R (mean₄ (density r)) = 0 := by
    rw [mean₄,show (3:Poly) = scalar 3 by rw [scalar_eq_ringHom,map_ofNat]]
    simp [rot_mul,rot_add,rot_scalar,rot_axial]
  have ho : R 1 = 0 := by simp [R,du_one,dv_one]
  simp only [rhs,rot_mul,hs,rot_sub,sq,rot_q,hm,ht,ho,mul_zero,zero_mul,zero_add,sub_zero]

theorem rhs_drive (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) :
    HighOrder 5 (R (rhs d.profiles) - R (R (speed d.profiles * Vpart d))) := by
  have hr := rot_order (drive_eq hd hf hs)
  rw [rot_sub,drive,rot_forcing] at hr
  have hg : HighOrder 5 (density d.profiles - Sraw d) :=
    ((fit_density hd hf hs).eq (fit_raw hd)).of_le (by decide)
  rw [rot_rhs]
  apply link _ hr
  rw [← mul_sub,← rot_sub]
  exact (rot_order hg).mul_left _

theorem part_image (hd : IsBoozerDisk U B p d) (hs : d.HasRadialSplit c) :
    ∃ Z, HighOrder 5 (speed d.profiles * Vpart d - R Z) := by
  have hp := prim_smooth hs.smooth
  have he := fit_rot hp (Fit.jetPoly_fit hd hp 4)
  have hv := (Fit.jetPoly_fit hd hs.smooth 4).eq
    (he.congr (G := d.particular) (prim_rot hs.smooth hs.centered))
  refine ⟨speed d.profiles * jetPoly (rotPrim d.particular) 4,?_⟩
  rw [rot_mul,rot_speed,zero_mul,zero_add,← mul_sub]
  exact hv.mul_left _

theorem inverse_eq (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) :
    HighOrder 5 (angularInverse (rhs d.profiles) - speed d.profiles * Vpart d) := by
  obtain ⟨Z,hz⟩ := part_image hd hs
  have h := rot_order (rot_order hz)
  rw [rot_sub,rot_sub] at h
  rw [angular_eq,back_congr (link (rhs_drive hd hf hs) h)]
  exact link (back_inverse Z) (swap hz)

def invSpeed (r : PressureProfiles) : Poly :=
  scalar (r.n⁻¹) - scalar (r.j₂ / r.n^2)*q

theorem inv_speed (r : PressureProfiles) (h : r.n ≠ 0) :
    HighOrder 4 (invSpeed r * speed r - 1) := by
  have h0 : scalar r.n⁻¹ * scalar r.n = 1 := by
    rw [← scalar_mul,inv_mul_cancel₀ h,scalar_one]
  have h1 : scalar r.n⁻¹ * scalar r.j₂ = scalar (r.j₂ / r.n^2) * scalar r.n := by
    rw [← scalar_mul,← scalar_mul]; congr 1; field_simp
  let a := scalar r.n⁻¹ * scalar r.j₄ - scalar (r.j₂ / r.n^2) *
    (scalar r.j₂ + scalar r.j₄*q)
  convert (q_order.pow 2).mul_right a using 1
  rw [invSpeed,speed]
  dsimp only [a]
  linear_combination h0 + q*h1

theorem fit_particular (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : Fit d 4 (particular d.profiles) d.particular := by
  obtain ⟨Z,hz⟩ := part_image hd hs
  have hβ : HighOrder 1 (Vpart d) := by
    have hc := cf_eq_of_highOrder hz (by decide : 0+0 < 5)
    rw [cf_mul_00,cf_speed,cf_rot00] at hc
    have hv : coeff (Vpart d) 0 0 = 0 := by
      funext l
      exact (mul_eq_zero.mp (congrFun hc l)).resolve_left hd.n_ne_zero
    refine highOrder_of_cf fun i j hij => ?_
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact hv
  have h1 := (inverse_eq hd hf hs).mul_left (invSpeed d.profiles)
  have h2 := (inv_speed d.profiles hd.n_ne_zero).mul hβ
  have he : HighOrder 5 (invSpeed d.profiles * angularInverse (rhs d.profiles) - Vpart d) := by
    convert h1.add h2 using 1; ring
  exact ((Fit.jetPoly_fit hd hs.smooth 4).replace (swap he)).trunc

end

end QS.DiskRows
