module

public import QS.Proofs.UnitShellField
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import QS.Lib.Vector3

/-! The axisymmetric field of a `UnitShell` is an equilibrium: `div B = 0` by symmetry
of the mixed partials, and `curl B × B = ∇(p ∘ Ψ)` by the Grad–Shafranov equation
(`UnitShell.Valid.shafranov`). The computation uses the atoms `c = ψ_ρ/ρ` and `c_z = ψ_ρz/ρ`, in
which every derivative is rational in the Cartesian coordinates. -/

@[expose] public section

namespace QS.UnitShell

open Filter Topology FillingExample RotationExample
open scoped ContDiff

variable {S : UnitShell}

theorem curl_congr' {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) : curl F x = curl G x := by
  simp only [curl, partialDeriv, h.fderiv_eq]

theorem divergence_congr' {F G : E3 → E3} {x : E3} (h : F =ᶠ[𝓝 x] G) :
    divergence F x = divergence G x := by
  simp only [divergence, partialDeriv, h.fderiv_eq]

theorem hasFDerivAt_comp_merid {f : ℝ × ℝ → ℝ} {x : E3} (hf : DifferentiableAt ℝ f (merid x))
    (hq : 0 < q x) :
    HasFDerivAt (fun y => f (merid y)) (lin3 (dρ f (merid x) * x 0 / Real.sqrt (q x))
      (dρ f (merid x) * x 1 / Real.sqrt (q x)) (dz f (merid x))) x := by
  have h := hf.hasFDerivAt.comp x (hasFDerivAt_merid hq)
  have hs : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have e : (fderiv ℝ f (merid x)).comp
      (((1 / (2 * Real.sqrt (q x))) • lin3 (2 * x 0) (2 * x 1) 0).prod (lin3 0 0 1)) =
      lin3 (dρ f (merid x) * x 0 / Real.sqrt (q x))
        (dρ f (merid x) * x 1 / Real.sqrt (q x)) (dz f (merid x)) := by
    apply lin3_ext
    intro v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.smul_apply, lin3_apply, smul_eq_mul]
    rw [pair_apply]
    simp only [dρ, dz]
    field_simp
    ring
  rw [← e]
  exact h

theorem Valid.contDiffOn_partial (hS : S.Valid) (v : ℝ × ℝ) :
    ContDiffOn ℝ ∞ (fun y => fderiv ℝ S.ψ y v) S.D :=
  (hS.smooth_ψ.fderiv_of_isOpen hS.open_D (by simp)).clm_apply contDiffOn_const

theorem Valid.differentiableAt_partial (hS : S.Valid) (v : ℝ × ℝ) {y : ℝ × ℝ} (hy : y ∈ S.D) :
    DifferentiableAt ℝ (fun y => fderiv ℝ S.ψ y v) y :=
  ((hS.contDiffOn_partial v).contDiffAt (hS.open_D.mem_nhds hy)).differentiableAt (by simp)

/-- Symmetry of the mixed partials of the flux. -/
theorem Valid.mixed (hS : S.Valid) {y : ℝ × ℝ} (hy : y ∈ S.D) :
    dρ (dz S.ψ) y = dz (dρ S.ψ) y := by
  have hc : ContDiffAt ℝ ∞ S.ψ y := hS.smooth_ψ.contDiffAt (hS.open_D.mem_nhds hy)
  have hsym := hc.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ S.ψ) y :=
    (hc.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  show fderiv ℝ (fun y => fderiv ℝ S.ψ y (0, 1)) y (1, 0) =
    fderiv ℝ (fun y => fderiv ℝ S.ψ y (1, 0)) y (0, 1)
  rw [fderiv_clm_apply (u := fun _ => ((0 : ℝ), (1 : ℝ))) hd (differentiableAt_const _),
    fderiv_clm_apply (u := fun _ => ((1 : ℝ), (0 : ℝ))) hd (differentiableAt_const _)]
  simpa using hsym (1, 0) (0, 1)

section Atoms

variable (hS : S.Valid) {x : E3} (hx : x ∈ S.V)
include hS hx

theorem Valid.hasFDerivAt_Z :
    HasFDerivAt (fun y => dz S.ψ (merid y))
      (lin3 (dz (dρ S.ψ) (merid x) / Real.sqrt (q x) * x 0)
        (dz (dρ S.ψ) (merid x) / Real.sqrt (q x) * x 1) (dz (dz S.ψ) (merid x))) x := by
  have h := hasFDerivAt_comp_merid (f := dz S.ψ) (hS.differentiableAt_partial (0, 1) hx)
    (hS.q_pos hx)
  rw [hS.mixed hx] at h
  exact d3_congr h (by ring) (by ring) rfl

theorem Valid.hasFDerivAt_c :
    HasFDerivAt (fun y => dρ S.ψ (merid y) / Real.sqrt (q y))
      (lin3 (x 0 * (dρ (dρ S.ψ) (merid x) - dρ S.ψ (merid x) / Real.sqrt (q x)) / q x)
        (x 1 * (dρ (dρ S.ψ) (merid x) - dρ S.ψ (merid x) / Real.sqrt (q x)) / q x)
        (dz (dρ S.ψ) (merid x) / Real.sqrt (q x))) x := by
  have hq := hS.q_pos hx
  have hD := hasFDerivAt_comp_merid (f := dρ S.ψ) (hS.differentiableAt_partial (1, 0) hx) hq
  have hr := d3_comp (Real.hasDerivAt_sqrt hq.ne') (hasFDerivAt_q x)
  have hr0 : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
  have h := d3_div hD hr hr0
  have hr2 : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hq.le
  set r := Real.sqrt (q x) with hrdef
  refine d3_congr h ?_ ?_ ?_
  · rw [← hr2]; field_simp
  · rw [← hr2]; field_simp
  · field_simp; ring

theorem Valid.hasFDerivAt_A :
    HasFDerivAt (fun y => S.A (S.Ψ y))
      (lin3 (deriv S.A (S.Ψ x) * (dρ S.ψ (merid x) / Real.sqrt (q x) * x 0))
        (deriv S.A (S.Ψ x) * (dρ S.ψ (merid x) / Real.sqrt (q x) * x 1))
        (deriv S.A (S.Ψ x) * dz S.ψ (merid x))) x := by
  have hd : HasDerivAt S.A (deriv S.A (S.Ψ x)) (S.Ψ x) :=
    ((hS.smooth_A.contDiffAt (isOpen_Ioo.mem_nhds (hS.mem_J hx))).differentiableAt
      (by simp)).hasDerivAt
  exact d3_congr (d3_comp hd (hS.hasFDerivAt_Ψ hx)) (by ring) (by ring) rfl

theorem Valid.hasFDerivAt_pres :
    HasFDerivAt S.pres
      (lin3 (deriv S.p (S.Ψ x) * (dρ S.ψ (merid x) / Real.sqrt (q x) * x 0))
        (deriv S.p (S.Ψ x) * (dρ S.ψ (merid x) / Real.sqrt (q x) * x 1))
        (deriv S.p (S.Ψ x) * dz S.ψ (merid x))) x := by
  have hd : HasDerivAt S.p (deriv S.p (S.Ψ x)) (S.Ψ x) :=
    ((hS.smooth_p.contDiffAt (isOpen_Ioo.mem_nhds (hS.mem_J hx))).differentiableAt
      (by simp)).hasDerivAt
  exact d3_congr (d3_comp hd (hS.hasFDerivAt_Ψ hx)) (by ring) (by ring) rfl

theorem Valid.shafranov_at :
    dρ (dρ S.ψ) (merid x) - dρ S.ψ (merid x) / Real.sqrt (q x) + dz (dz S.ψ) (merid x) =
      -(q x * deriv S.p (S.Ψ x)) - S.A (S.Ψ x) * deriv S.A (S.Ψ x) := by
  have h := hS.shafranov _ hx
  rw [show (merid x).1 = Real.sqrt (q x) from rfl, Real.sq_sqrt (hS.q_pos hx).le] at h
  exact h

theorem Valid.B_eventually :
    S.B =ᶠ[𝓝 x] fun y => !₂[(y 0 * dz S.ψ (merid y) - S.A (S.Ψ y) * y 1) / q y,
      (y 1 * dz S.ψ (merid y) + S.A (S.Ψ y) * y 0) / q y,
      -(dρ S.ψ (merid y) / Real.sqrt (q y))] :=
  Filter.eventually_of_mem (hS.isOpen_V.mem_nhds hx) fun _ hy => hS.B_eq hy

end Atoms

/-- Grad–Shafranov, divergence part. -/
theorem Valid.divergence_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) : divergence S.B x = 0 := by
  have hq0 : q x ≠ 0 := (hS.q_pos hx).ne'
  have hZ := hS.hasFDerivAt_Z hx
  have hA := hS.hasFDerivAt_A hx
  have h0 := d3_div (d3_sub (d3_mul (hasFDerivAt_coord0 x) hZ) (d3_mul hA (hasFDerivAt_coord1 x)))
    (hasFDerivAt_q x) hq0
  have h1 := d3_div (d3_add (d3_mul (hasFDerivAt_coord1 x) hZ) (d3_mul hA (hasFDerivAt_coord0 x)))
    (hasFDerivAt_q x) hq0
  have h2 := d3_neg (hS.hasFDerivAt_c hx)
  rw [divergence_congr' (hS.B_eventually hx), divergence_vec3 h0 h1 h2]
  set c := dρ S.ψ (merid x) / Real.sqrt (q x)
  set cz := dz (dρ S.ψ) (merid x) / Real.sqrt (q x)
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [hqx] at hq0 ⊢
  field_simp
  ring

/-- Grad–Shafranov, force balance. -/
theorem Valid.balance_B (hS : S.Valid) {x : E3} (hx : x ∈ S.V) :
    cross (curl S.B x) (S.B x) = gradient S.pres x := by
  have hq0 : q x ≠ 0 := (hS.q_pos hx).ne'
  have hZ := hS.hasFDerivAt_Z hx
  have hA := hS.hasFDerivAt_A hx
  have h0 := d3_div (d3_sub (d3_mul (hasFDerivAt_coord0 x) hZ) (d3_mul hA (hasFDerivAt_coord1 x)))
    (hasFDerivAt_q x) hq0
  have h1 := d3_div (d3_add (d3_mul (hasFDerivAt_coord1 x) hZ) (d3_mul hA (hasFDerivAt_coord0 x)))
    (hasFDerivAt_q x) hq0
  have h2 := d3_neg (hS.hasFDerivAt_c hx)
  have hGS := hS.shafranov_at hx
  rw [curl_congr' (hS.B_eventually hx), curl_vec3 h0 h1 h2,
    gradient_of_lin3 (hS.hasFDerivAt_pres hx),
    hS.B_eq hx]
  set c := dρ S.ψ (merid x) / Real.sqrt (q x)
  set cz := dz (dρ S.ψ) (merid x) / Real.sqrt (q x)
  have hqx : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  rw [hqx] at hq0 hGS ⊢
  apply ext3 <;>
    simp only [cross_apply0, cross_apply1, cross_apply2, vec3_apply0, vec3_apply1, vec3_apply2,
      fin3_apply0, fin3_apply1, fin3_apply2]
  · first
    | (linear_combination (norm := skip) (-(c * x 0) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)
    | (linear_combination (norm := skip) ((c * x 0) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)
  · first
    | (linear_combination (norm := skip) (-(c * x 1) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)
    | (linear_combination (norm := skip) ((c * x 1) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)
  · first
    | (linear_combination (norm := skip) (-(dz S.ψ (merid x)) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)
    | (linear_combination (norm := skip) ((dz S.ψ (merid x)) / (x 0 ^ 2 + x 1 ^ 2)) * hGS
       field_simp
       ring)

theorem Valid.equilibrium (hS : S.Valid) : IsEquilibrium S.V S.B S.pres where
  isOpen := hS.isOpen_V
  field_smooth := hS.contDiffOn_B
  pressure_smooth := hS.contDiffOn_pres
  nonzero _ hx := hS.B_ne_zero hx
  solenoidal _ hx := hS.divergence_B hx
  balance _ hx := hS.balance_B hx

end QS.UnitShell
