module

public import QS.Proofs.ZeroMomentExampleLabel
public import QS.Proofs.FillingExampleCalculus
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.FillingExampleResonant
import QS.Proofs.FillingExampleGeometry
import QS.Proofs.RotationExampleAction
import QS.Proofs.ZeroMomentExampleBalance
import QS.Proofs.MeridianLabelExists
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The label at exponent two in meridian coordinates `(t, z) = (R², z)`.

`IsMeridianLabel D f` is the Grad–Shafranov problem for `Ψ = f²` written in
`(t, z)`, where `Δ* = 4 t ∂ₜₜ + ∂zz`: `4 t ∂ₜₜ(f²) + ∂zz(f²) = 16 t f`, with
`f = (t - 1)²/4 + z² + O₃` at `(1, 0)`. The proof of `exists_meridianLabel` uses a majorant
series.

For every axisymmetric primitive `Ψ = g(R², z)` the cylindrical formula
`curl (rankOneField Ψ) = ((4 t g_tt + g_zz)/t) K` is proved here (`curl_rankOneField_mer`).
It turns a meridian label into a signed label in space (`IsMeridianLabel.isSignedLabel`), which
proves `exists_signedLabel` from `exists_meridianLabel`. -/

@[expose] public section

namespace QS.ZeroMomentExample

open FillingExample RotationExample Real
open scoped ContDiff

/-- Meridian coordinates `(t, z) = (R², z)`. -/
noncomputable def mer (x : E3) : ℝ × ℝ := (q x, x 2)

/-- The Grad–Shafranov equation at exponent two, `G = 8 R²`, for `Ψ = f²` in the coordinates
`(t, z) = (R², z)`, with the normalization `f = (t - 1)²/4 + z² + O₃` (equivalently
`f = (R - 1)² + z² + O₃`). -/
structure IsMeridianLabel (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ) : Prop where
  isOpen : IsOpen D
  core : ((1 : ℝ), (0 : ℝ)) ∈ D
  pos : ∀ p ∈ D, 0 < p.1
  smooth : ContDiffOn ℝ ∞ f D
  pde : ∀ p ∈ D, 4 * p.1 * fderiv ℝ (fderiv ℝ fun r => f r ^ 2) p (1, 0) (1, 0) +
      fderiv ℝ (fderiv ℝ fun r => f r ^ 2) p (0, 1) (0, 1) = 16 * p.1 * f p
  value : f (1, 0) = 0
  critical : fderiv ℝ f (1, 0) = 0
  hessian : ∀ a b : ℝ × ℝ, fderiv ℝ (fderiv ℝ f) (1, 0) a b = a.1 * b.1 / 2 + 2 * (a.2 * b.2)

/-- **Existence of a meridian label at exponent two**. In `x = R - 1`, `y = z`, the formal solution
`v = x² + y² + w` with `G = 8 (1 + x)²` is built coefficientwise in `ζ^a ζ̄^b`,
`ζ = x + i y` (`QS.MeridianLabel.resid_coef`); its convergence (`QS.MeridianLabel.coef_bound`)
and evaluation (`QS.MeridianLabel.isPlanarLabel_of_formal`) give a smooth planar label on a small
ball, and `f(t, z) = v(√t - 1, z)` (`QS.MeridianLabel.IsPlanarLabel.meridian`). -/
theorem exists_meridianLabel : ∃ (D : Set (ℝ × ℝ)) (f : ℝ × ℝ → ℝ), IsMeridianLabel D f := by
  obtain ⟨D, f, h1, h2, h3, h4, h5, h6, h7, h8⟩ := QS.MeridianLabel.exists_meridian
  exact ⟨D, f, ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-! ### Calculus in meridian coordinates -/

/-- `∂ₜ g`. -/
noncomputable def pt (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (1, 0)

/-- `∂z g`. -/
noncomputable def pz (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ g p (0, 1)

theorem hasFDerivAt_mer (x : E3) :
    HasFDerivAt mer ((lin3 (2 * x 0) (2 * x 1) 0).prod (lin3 0 0 1)) x :=
  (hasFDerivAt_q x).prodMk (hasFDerivAt_coord2 x)

theorem pair_eq (a b : ℝ) : ((a, b) : ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ)) + b • ((0 : ℝ), (1 : ℝ)) := by
  ext <;> simp

theorem apply_pair (L : ℝ × ℝ →L[ℝ] ℝ) (a b : ℝ) :
    L (a, b) = a * L (1, 0) + b * L (0, 1) := by
  rw [pair_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]

theorem d3_mer {g : ℝ × ℝ → ℝ} {x : E3} (hg : DifferentiableAt ℝ g (mer x)) :
    HasFDerivAt (fun y => g (mer y))
      (lin3 (2 * x 0 * pt g (mer x)) (2 * x 1 * pt g (mer x)) (pz g (mer x))) x := by
  refine (hg.hasFDerivAt.comp x (hasFDerivAt_mer x)).congr_fderiv (lin3_ext fun w => ?_)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, lin3_apply]
  rw [apply_pair]
  simp only [pt, pz]
  ring

theorem mer_rot (θ : ℝ) (x : E3) : mer (rotatePoint 0 north θ x) = mer x := by
  simp only [mer, q_rot, rot_apply2]

theorem mer_Γ {x : E3} (hx : x ∈ Γ) : mer x = (1, 0) := by
  simp only [mer, hx.1, hx.2]

theorem contDiff_mer : ContDiff ℝ ∞ mer :=
  (contDiff_q ∞).prodMk (contDiff_coord ∞ 2)

theorem continuous_mer : Continuous mer := contDiff_mer.continuous

variable {D : Set (ℝ × ℝ)}

theorem pt_smooth (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (pt g) D :=
  (hg.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem pz_smooth (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (pz g) D :=
  (hg.fderiv_of_isOpen hD (m := ∞) (by simp)).clm_apply contDiffOn_const

theorem differentiableAt_of_smooth (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D)
    {p : ℝ × ℝ} (hp : p ∈ D) : DifferentiableAt ℝ g p :=
  (hg.contDiffAt (hD.mem_nhds hp)).differentiableAt (by simp)

theorem fderiv_pt (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D) {p : ℝ × ℝ}
    (hp : p ∈ D) (w : ℝ × ℝ) : fderiv ℝ (pt g) p w = fderiv ℝ (fderiv ℝ g) p w (1, 0) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.fderiv_of_isOpen hD (m := ∞) (by simp)).contDiffAt (hD.mem_nhds hp)).differentiableAt
      (by simp)
  unfold pt
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem fderiv_pz (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D) {p : ℝ × ℝ}
    (hp : p ∈ D) (w : ℝ × ℝ) : fderiv ℝ (pz g) p w = fderiv ℝ (fderiv ℝ g) p w (0, 1) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ g) p :=
    ((hg.fderiv_of_isOpen hD (m := ∞) (by simp)).contDiffAt (hD.mem_nhds hp)).differentiableAt
      (by simp)
  unfold pz
  rw [fderiv_clm_apply hd (differentiableAt_const _)]
  simp

theorem gradient_mer {g : ℝ × ℝ → ℝ} {x : E3} (hg : DifferentiableAt ℝ g (mer x)) :
    gradient (fun y => g (mer y)) x =
      !₂[2 * x 0 * pt g (mer x), 2 * x 1 * pt g (mer x), pz g (mer x)] :=
  gradient_of_lin3 (d3_mer hg)

/-- The rank-one field of an axisymmetric primitive in components. -/
theorem rankOneField_mer {g : ℝ × ℝ → ℝ} {x : E3} (hg : DifferentiableAt ℝ g (mer x))
    (hq : q x ≠ 0) :
    rankOneField (fun y => g (mer y)) x =
      !₂[(x 0 * pz g (mer x) - x 1) / q x, (x 1 * pz g (mer x) + x 0) / q x,
        -2 * pt g (mer x)] := by
  rw [rankOneField, gradient_mer hg, cross_north_apply]
  have hq' : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  apply ext3 <;> simp [cross_apply0, cross_apply1, cross_apply2] <;> field_simp <;>
    (try rw [hq']) <;> ring

/-- **The cylindrical current** `curl (rankOneField Ψ) = (Δ*Ψ / R²) K` for `Ψ = g(R², z)`,
with `Δ* = 4 t ∂ₜₜ + ∂zz`. -/
theorem curl_rankOneField_mer (hD : IsOpen D) {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g D)
    {x : E3} (hx : mer x ∈ D) (hq : 0 < q x) :
    curl (rankOneField fun y => g (mer y)) x =
      ((4 * q x * fderiv ℝ (pt g) (mer x) (1, 0) + fderiv ℝ (pz g) (mer x) (0, 1)) / q x) •
        cross north x := by
  have hW : IsOpen {y : E3 | 0 < q y ∧ mer y ∈ D} :=
    (isOpen_lt continuous_const (contDiff_q 0).continuous).inter (hD.preimage continuous_mer)
  have heq : (rankOneField fun y => g (mer y)) =ᶠ[nhds x] fun y =>
      (!₂[(y 0 * pz g (mer y) - y 1) / q y, (y 1 * pz g (mer y) + y 0) / q y,
        -2 * pt g (mer y)] : E3) :=
    Filter.eventually_of_mem (hW.mem_nhds ⟨hq, hx⟩) fun y hy =>
      rankOneField_mer (differentiableAt_of_smooth hD hg hy.2) hy.1.ne'
  have hPt := d3_mer (differentiableAt_of_smooth hD (pt_smooth hD hg) hx)
  have hPz := d3_mer (differentiableAt_of_smooth hD (pz_smooth hD hg) hx)
  have h0 := d3_div (d3_sub (d3_mul (hasFDerivAt_coord0 x) hPz) (hasFDerivAt_coord1 x))
    (hasFDerivAt_q x) hq.ne'
  have h1 := d3_div (d3_add (d3_mul (hasFDerivAt_coord1 x) hPz) (hasFDerivAt_coord0 x))
    (hasFDerivAt_q x) hq.ne'
  have h2 := d3_mul (hasFDerivAt_lin3_const (-2) x) hPt
  rw [curl_congr' heq, curl_vec3 h0 h1 h2, cross_north_apply]
  have hq' : q x = x 0 ^ 2 + x 1 ^ 2 := rfl
  apply ext3 <;> simp <;> field_simp <;> rw [hq'] <;> simp only [pt, pz] <;> ring

/-! ### From the meridian label to the signed label -/

namespace IsMeridianLabel

variable {f : ℝ × ℝ → ℝ} (h : IsMeridianLabel D f)
include h

/-- The solid of revolution of `D`. -/
theorem isOpen_preimage : IsOpen (mer ⁻¹' D) := h.isOpen.preimage continuous_mer

theorem current {x : E3} (hx : mer x ∈ D) :
    curl (rankOneField fun y => f (mer y) ^ 2) x = (16 * f (mer x)) • cross north x := by
  have hq : 0 < q x := h.pos _ hx
  have hg : ContDiffOn ℝ ∞ (fun r => f r ^ 2) D := h.smooth.pow 2
  rw [curl_rankOneField_mer h.isOpen hg hx hq, fderiv_pt h.isOpen hg hx,
    fderiv_pz h.isOpen hg hx]
  have hpde := h.pde _ hx
  have hm : (mer x).1 = q x := rfl
  rw [hm] at hpde
  rw [hpde]
  congr 1
  field_simp

theorem critical_mer {x : E3} (hx : x ∈ Γ) : fderiv ℝ (fun y => f (mer y)) x = 0 := by
  have hd := differentiableAt_of_smooth (p := mer x) h.isOpen h.smooth
    (by rw [mer_Γ hx]; exact h.core)
  rw [(d3_mer hd).fderiv]
  simp only [pt, pz, mer_Γ hx, h.critical, zero_apply, mul_zero]
  ext w
  simp [lin3_apply]

theorem hessian_mer {x : E3} (hx : x ∈ Γ) (w₁ w₂ : E3) :
    fderiv ℝ (fderiv ℝ fun y => f (mer y)) x w₁ w₂ =
      2 * (inner ℝ x w₁ * inner ℝ x w₂ + w₁ 2 * w₂ 2) := by
  have hxD : mer x ∈ D := by rw [mer_Γ hx]; exact h.core
  have hWn : mer ⁻¹' D ∈ nhds x := h.isOpen_preimage.mem_nhds hxD
  have hsm : ContDiffOn ℝ ∞ (fun y => f (mer y)) (mer ⁻¹' D) :=
    h.smooth.comp contDiff_mer.contDiffOn fun y hy => hy
  have hDv : DifferentiableAt ℝ (fderiv ℝ fun y => f (mer y)) x :=
    ((hsm.fderiv_of_isOpen h.isOpen_preimage (m := ∞) (by simp)).contDiffAt hWn).differentiableAt
      (by simp)
  have hca := fderiv_clm_apply hDv (differentiableAt_const w₂)
  have hsw : fderiv ℝ (fderiv ℝ fun y => f (mer y)) x w₁ w₂ =
      fderiv ℝ (fun y => fderiv ℝ (fun y => f (mer y)) y w₂) x w₁ := by
    rw [hca]; simp
  rw [hsw]
  -- `y ↦ D(f ∘ mer)(y) w₂` near `x`
  have heq : (fun y => fderiv ℝ (fun y => f (mer y)) y w₂) =ᶠ[nhds x] fun y =>
      2 * y 0 * w₂ 0 * pt f (mer y) + 2 * y 1 * w₂ 1 * pt f (mer y) + w₂ 2 * pz f (mer y) := by
    refine Filter.eventually_of_mem hWn fun y hy => ?_
    beta_reduce
    rw [(d3_mer (differentiableAt_of_smooth h.isOpen h.smooth hy)).fderiv, lin3_apply]
    ring
  have hPt := d3_mer (differentiableAt_of_smooth h.isOpen (pt_smooth h.isOpen h.smooth) hxD)
  have hPz := d3_mer (differentiableAt_of_smooth h.isOpen (pz_smooth h.isOpen h.smooth) hxD)
  have hall := d3_add (d3_add
    (d3_mul (d3_mul (hasFDerivAt_lin3_const (2 * w₂ 0) x) (hasFDerivAt_coord0 x)) hPt)
    (d3_mul (d3_mul (hasFDerivAt_lin3_const (2 * w₂ 1) x) (hasFDerivAt_coord1 x)) hPt))
    (d3_mul (hasFDerivAt_lin3_const (w₂ 2) x) hPz)
  have ht : pt f (mer x) = 0 := by simp [pt, mer_Γ hx, h.critical]
  have hz : pz f (mer x) = 0 := by simp [pz, mer_Γ hx, h.critical]
  have e1 : (fun y : E3 => 2 * y 0 * w₂ 0 * pt f (mer y) + 2 * y 1 * w₂ 1 * pt f (mer y) +
      w₂ 2 * pz f (mer y)) = fun y => 2 * w₂ 0 * y 0 * pt f (mer y) +
        2 * w₂ 1 * y 1 * pt f (mer y) + w₂ 2 * pz f (mer y) := by
    funext y; ring
  have e_tt : pt (pt f) (mer x) = 1 / 2 := by
    show fderiv ℝ (pt f) (mer x) (1, 0) = _
    rw [fderiv_pt h.isOpen h.smooth hxD, mer_Γ hx, h.hessian]; norm_num
  have e_zt : pz (pt f) (mer x) = 0 := by
    show fderiv ℝ (pt f) (mer x) (0, 1) = _
    rw [fderiv_pt h.isOpen h.smooth hxD, mer_Γ hx, h.hessian]; norm_num
  have e_tz : pt (pz f) (mer x) = 0 := by
    show fderiv ℝ (pz f) (mer x) (1, 0) = _
    rw [fderiv_pz h.isOpen h.smooth hxD, mer_Γ hx, h.hessian]; norm_num
  have e_zz : pz (pz f) (mer x) = 2 := by
    show fderiv ℝ (pz f) (mer x) (0, 1) = _
    rw [fderiv_pz h.isOpen h.smooth hxD, mer_Γ hx, h.hessian]; norm_num
  rw [ht, hz, e_tt, e_zt, e_tz, e_zz] at hall
  rw [heq.fderiv_eq, e1, hall.fderiv, lin3_apply]
  simp [inner_eq3, hx.2]
  ring

/-- **A meridian label gives a signed label** on the solid of revolution of `D`. -/
theorem isSignedLabel : IsSignedLabel (mer ⁻¹' D) fun x => f (mer x) where
  isOpen := h.isOpen_preimage
  axis := fun x hx => by
    show mer x ∈ D
    rw [mer_Γ hx]; exact h.core
  q_pos := fun x hx => h.pos _ hx
  rot_mem := fun θ x hx => by
    show mer (rotatePoint 0 north θ x) ∈ D
    rw [mer_rot]; exact hx
  smooth := h.smooth.comp contDiff_mer.contDiffOn fun y hy => hy
  rot := fun θ x _ => by simp only [mer_rot]
  current := fun x hx => h.current hx
  value := fun x hx => by simp only [mer_Γ hx, h.value]
  critical := fun x hx => h.critical_mer hx
  hessian := fun x hx w₁ w₂ => h.hessian_mer hx w₁ w₂

end IsMeridianLabel

/-- The signed label of the witness, from the open meridian lemma. -/
theorem exists_signedLabel : ∃ (W : Set E3) (v : E3 → ℝ), IsSignedLabel W v := by
  obtain ⟨D, f, h⟩ := exists_meridianLabel
  exact ⟨_, _, h.isSignedLabel⟩

end QS.ZeroMomentExample
