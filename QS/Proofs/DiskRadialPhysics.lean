module

public import QS.Defs.DiskTransport
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import QS.Proofs.DiskRadialData
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The radial force equation from `curl B × B = ∇p` on a normalized
Boozer disk: pull back the curl through `X`, take the radial combination off the axis and pass
to the axis by continuity. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

/-! ### The curl in coordinates -/

/-- The antisymmetrized derivatives of the covariant pairings `⟪B ∘ X, ∂ X⟫` are the curl of `B`
paired with the coordinate area element. -/
public theorem pullback_curl {X : ℝ × ℝ × ℝ → E3} {B : E3 → E3} {y : ℝ × ℝ × ℝ}
    (hX : ContDiffAt ℝ 2 X y) (hB : DifferentiableAt ℝ B (X y)) (i j : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y => inner ℝ (B (X y)) (fderiv ℝ X y j)) y i -
      fderiv ℝ (fun y => inner ℝ (B (X y)) (fderiv ℝ X y i)) y j =
      inner ℝ (cross (curl B (X y)) (fderiv ℝ X y i)) (fderiv ℝ X y j) := by
  have hXd : DifferentiableAt ℝ X y := hX.differentiableAt (by norm_num)
  have hBX : DifferentiableAt ℝ (fun y => B (X y)) y := hB.comp y hXd
  have hDX : DifferentiableAt ℝ (fderiv ℝ X) y :=
    (hX.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hj : DifferentiableAt ℝ (fun y => fderiv ℝ X y j) y :=
    hDX.clm_apply (differentiableAt_const j)
  have hi : DifferentiableAt ℝ (fun y => fderiv ℝ X y i) y :=
    hDX.clm_apply (differentiableAt_const i)
  rw [fderiv_inner_apply ℝ hBX hj, fderiv_inner_apply ℝ hBX hi]
  have e1 : fderiv ℝ (fun y => fderiv ℝ X y j) y i = fderiv ℝ (fderiv ℝ X) y i j := by
    rw [fderiv_clm_apply hDX (differentiableAt_const j)]; simp
  have e2 : fderiv ℝ (fun y => fderiv ℝ X y i) y j = fderiv ℝ (fderiv ℝ X) y j i := by
    rw [fderiv_clm_apply hDX (differentiableAt_const i)]; simp
  have hsym := hX.isSymmSndFDerivAt (by simp) i j
  have hcomp : fderiv ℝ (fun y => B (X y)) y = (fderiv ℝ B (X y)).comp (fderiv ℝ X y) :=
    fderiv_comp y hB hXd
  rw [e1, e2, hsym, hcomp]
  simp only [ContinuousLinearMap.comp_apply]
  rw [← inner_fderiv_sub_inner_fderiv B (X y) (fderiv ℝ X y i) (fderiv ℝ X y j)]
  ring

/-! ### Derivatives along lines -/

public theorem fderiv_apply_of_hasDerivAt {F : ℝ × ℝ × ℝ → ℝ} {y e : ℝ × ℝ × ℝ} {c : ℝ}
    (hF : DifferentiableAt ℝ F y) (h : HasDerivAt (fun t : ℝ => F (y + t • e)) c 0) :
    fderiv ℝ F y e = c := by
  have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h2 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • e) := by
    simpa using hF.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) hl).unique h

public theorem hasDerivAt_line_of_differentiableAt {F : ℝ × ℝ × ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hF : DifferentiableAt ℝ F y) (e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => F (y + t • e)) (fderiv ℝ F y e) 0 := by
  have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h2 : HasFDerivAt F (fderiv ℝ F y) (y + (0 : ℝ) • e) := by
    simpa using hF.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) hl

public theorem hasDerivAt_u_line (y e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => (y + t • e).2.1) e.2.1 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.2.1).const_add y.2.1

public theorem hasDerivAt_v_line (y e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => (y + t • e).2.2) e.2.2 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.2.2).const_add y.2.2

public theorem hasDerivAt_ψ_line (y e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => ψ (y + t • e).2) (y.2.1 * e.2.1 + y.2.2 * e.2.2) 0 := by
  have h := (((hasDerivAt_u_line y e).pow 2).add ((hasDerivAt_v_line y e).pow 2)).div_const 2
  convert h using 1
  · funext t; simp [ψ, q]
  · simp; ring

/-- A profile composed with `ψ`, differentiated along a line. -/
public theorem hasDerivAt_profile_line {f : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (ψ y.2)) (e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => f (ψ (y + t • e).2))
      (deriv f (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2)) 0 := by
  have h := hasDerivAt_ψ_line y e
  have hf' : HasDerivAt f (deriv f (ψ y.2)) (ψ (y + (0 : ℝ) • e).2) := by
    simpa using hf.hasDerivAt
  exact hf'.comp (0 : ℝ) h

/-! ### The normalized disk -/

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}

public theorem profile_differentiableAt {f : ℝ → ℝ} {δ h : ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 δ))
    (h0 : 0 < h) (hδ : h < δ) : DifferentiableAt ℝ f h :=
  (hf.contDiffAt (Ico_mem_nhds h0 hδ)).differentiableAt (by simp)

public theorem slope_eq_deriv {f : ℝ → ℝ} {h : ℝ} (h0 : 0 < h) : BoozerDisk.slope f h = deriv f h :=
  derivWithin_of_mem_nhds (Ici_mem_nhds h0)

public theorem slope_I_eq (hd : IsBoozerDisk U B p d) {h : ℝ} (h0 : 0 < h) (hδ : h < d.δ) :
    BoozerDisk.slope d.I h = 2 * d.J h + 2 * h * deriv d.J h := by
  rw [slope_eq_deriv h0]
  have hJ := (profile_differentiableAt hd.smooth_J h0 hδ).hasDerivAt
  have hev : d.I =ᶠ[𝓝 h] fun x => 2 * x * d.J x := by
    filter_upwards [Ico_mem_nhds h0 hδ] with x hx using hd.angular_factor x hx
  rw [hev.deriv_eq]
  have hd2 : HasDerivAt (fun x => 2 * x * d.J x) (2 * d.J h + 2 * h * deriv d.J h) h := by
    have := ((hasDerivAt_id h).const_mul 2).mul hJ
    convert this using 1
    · funext x; simp
    · simp
  exact hd2.deriv

public theorem differentiableAt_profile3 {f : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f (ψ y.2)) : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => f (ψ y.2)) y :=
  hf.comp y (((contDiff_ψ.comp contDiff_snd).differentiable (by simp)) y)

public theorem fderiv_profile3 {f : ℝ → ℝ} {y : ℝ × ℝ × ℝ} (hf : DifferentiableAt ℝ f (ψ y.2))
    (e : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ × ℝ => f (ψ y.2)) y e =
      deriv f (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2) :=
  fderiv_apply_of_hasDerivAt (differentiableAt_profile3 hf) (hasDerivAt_profile_line hf e)

theorem fderiv_cu {f : ℝ × ℝ × ℝ → ℝ} {Jp : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hβ : DifferentiableAt ℝ f y) (hJ : DifferentiableAt ℝ Jp (ψ y.2)) (e : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ × ℝ => y.2.1 * f y - y.2.2 * Jp (ψ y.2)) y e =
      e.2.1 * f y + y.2.1 * fderiv ℝ f y e -
        (e.2.2 * Jp (ψ y.2) + y.2.2 * (deriv Jp (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) := by
  have hu : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.1) y := by fun_prop
  have hv : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.2) y := by fun_prop
  apply fderiv_apply_of_hasDerivAt ((hu.mul hβ).sub (hv.mul (differentiableAt_profile3 hJ)))
  have h := ((hasDerivAt_u_line y e).mul (hasDerivAt_line_of_differentiableAt hβ e)).sub
    ((hasDerivAt_v_line y e).mul (hasDerivAt_profile_line hJ e))
  convert h using 1
  simp

theorem fderiv_cv {f : ℝ × ℝ × ℝ → ℝ} {Jp : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hβ : DifferentiableAt ℝ f y) (hJ : DifferentiableAt ℝ Jp (ψ y.2)) (e : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun y : ℝ × ℝ × ℝ => y.2.2 * f y + y.2.1 * Jp (ψ y.2)) y e =
      e.2.2 * f y + y.2.2 * fderiv ℝ f y e +
        (e.2.1 * Jp (ψ y.2) + y.2.1 * (deriv Jp (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) := by
  have hu : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.1) y := by fun_prop
  have hv : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.2.2) y := by fun_prop
  apply fderiv_apply_of_hasDerivAt ((hv.mul hβ).add (hu.mul (differentiableAt_profile3 hJ)))
  have h := ((hasDerivAt_v_line y e).mul (hasDerivAt_line_of_differentiableAt hβ e)).add
    ((hasDerivAt_u_line y e).mul (hasDerivAt_profile_line hJ e))
  convert h using 1
  simp

/-- The force paired with a coordinate vector, for `B = s W`. -/
theorem inner_cross_W (c Xl Xu Xv Xk : E3) (s w u v : ℝ) :
    inner ℝ (cross c (s • (Xl + w • (u • Xv - v • Xu)))) Xk =
      s * (inner ℝ (cross c Xl) Xk +
        w * (u * inner ℝ (cross c Xv) Xk - v * inner ℝ (cross c Xu) Xk)) := by
  rw [cross_smul_right, real_inner_smul_left, inner_cross_eq, cross_add_left, cross_smul_left,
    cross_sub_left, cross_smul_left, cross_smul_left, inner_add_right, real_inner_smul_right,
    inner_sub_right, real_inner_smul_right, real_inner_smul_right, ← inner_cross_eq,
    ← inner_cross_eq, ← inner_cross_eq]

theorem R_eq_coord (f : ℝ × ℝ × ℝ → ℝ) (y : ℝ × ℝ × ℝ) :
    R f y = -y.2.2 * fderiv ℝ f y (0, 1, 0) + y.2.1 * fderiv ℝ f y (0, 0, 1) := by
  simp only [R]
  rw [show ((0 : ℝ), -y.2.2, y.2.1) = (-y.2.2) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
      y.2.1 • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul]

/-- The radial force equation off the axis. -/
theorem force_off_axis (hd : IsBoozerDisk U B p d) {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain)
    (hpos : 0 < ψ y.2) :
    along d.omega d.β y = BoozerDisk.slope d.G (ψ y.2) +
      d.omega (ψ y.2) * BoozerDisk.slope d.I (ψ y.2) +
      BoozerDisk.slope d.pPhys (ψ y.2) * d.S y := by
  have hδ : ψ y.2 < d.δ := mem_domain.1 hy
  have hnhds : d.domain ∈ 𝓝 y := (isOpen_domain d).mem_nhds hy
  have hXc : ContDiffAt ℝ 2 d.X y := (hd.smooth.contDiffAt hnhds).of_le (by norm_num)
  have hXd : DifferentiableAt ℝ d.X y := hXc.differentiableAt (by norm_num)
  have hU : d.X y ∈ U := hd.image ⟨y, hy, rfl⟩
  have hUn : U ∈ 𝓝 (d.X y) := hd.equilibrium.isOpen.mem_nhds hU
  have hBd : DifferentiableAt ℝ B (d.X y) :=
    (hd.equilibrium.field_smooth.contDiffAt hUn).differentiableAt (by simp)
  have hPd : DifferentiableAt ℝ p (d.X y) :=
    (hd.equilibrium.pressure_smooth.contDiffAt hUn).differentiableAt (by simp)
  have hβs : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hβ : DifferentiableAt ℝ d.β y := differentiableAt_of_tube hβs hδ
  have hJ := profile_differentiableAt hd.smooth_J hpos hδ
  have hG := profile_differentiableAt hd.smooth_G hpos hδ
  have hP := profile_differentiableAt hd.smooth_pressure hpos hδ
  have evu : (fun y => inner ℝ (B (d.X y)) (fderiv ℝ d.X y (0, 1, 0))) =ᶠ[𝓝 y]
      (fun y : ℝ × ℝ × ℝ => y.2.1 * d.β y - y.2.2 * d.J (ψ y.2)) := by
    filter_upwards [hnhds] with x hx using hd.covariant_u x hx
  have evv : (fun y => inner ℝ (B (d.X y)) (fderiv ℝ d.X y (0, 0, 1))) =ᶠ[𝓝 y]
      (fun y : ℝ × ℝ × ℝ => y.2.2 * d.β y + y.2.1 * d.J (ψ y.2)) := by
    filter_upwards [hnhds] with x hx using hd.covariant_v x hx
  have evl : (fun y => inner ℝ (B (d.X y)) (fderiv ℝ d.X y (1, 0, 0))) =ᶠ[𝓝 y]
      (fun y : ℝ × ℝ × ℝ => d.G (ψ y.2)) := by
    filter_upwards [hnhds] with x hx using hd.longitudinal x hx
  have evp : (fun y => p (d.X y)) =ᶠ[𝓝 y] (fun y : ℝ × ℝ × ℝ => d.pPhys (ψ y.2)) := by
    filter_upwards [hnhds] with x hx using hd.pressure x hx
  -- the curl in coordinates
  have Alu := pullback_curl hXc hBd (1, 0, 0) (0, 1, 0)
  have Avu := pullback_curl hXc hBd (0, 0, 1) (0, 1, 0)
  have Alv := pullback_curl hXc hBd (1, 0, 0) (0, 0, 1)
  have Auv := pullback_curl hXc hBd (0, 1, 0) (0, 0, 1)
  rw [evu.fderiv_eq, evl.fderiv_eq, fderiv_cu hβ hJ, fderiv_profile3 hG] at Alu
  rw [evu.fderiv_eq, evv.fderiv_eq, fderiv_cu hβ hJ, fderiv_cv hβ hJ] at Avu
  rw [evv.fderiv_eq, evl.fderiv_eq, fderiv_cv hβ hJ, fderiv_profile3 hG] at Alv
  rw [evu.fderiv_eq, evv.fderiv_eq, fderiv_cu hβ hJ, fderiv_cv hβ hJ] at Auv
  -- force balance paired with the coordinate vectors
  have key : ∀ k : ℝ × ℝ × ℝ, inner ℝ (cross (curl B (d.X y)) (B (d.X y)))
      (fderiv ℝ d.X y k) = fderiv ℝ (fun y : ℝ × ℝ × ℝ => d.pPhys (ψ y.2)) y k := by
    intro k
    have hchain : fderiv ℝ (fun y => p (d.X y)) y k = fderiv ℝ p (d.X y) (fderiv ℝ d.X y k) := by
      rw [show (fun y => p (d.X y)) = p ∘ d.X from rfl, fderiv_comp y hPd hXd]; rfl
    rw [hd.equilibrium.balance (d.X y) hU, ← fderiv_eq_inner_gradient, ← hchain,
      evp.fderiv_eq]
  have equ := key (0, 1, 0)
  have eqv := key (0, 0, 1)
  rw [hd.contravariant y hy] at equ eqv
  simp only [W, Xl, Xu, Xv] at equ eqv
  rw [inner_cross_W, inner_cross_self_right, fderiv_profile3 hP] at equ
  rw [inner_cross_W, inner_cross_self_right, fderiv_profile3 hP] at eqv
  rw [← Alu, ← Avu] at equ
  rw [← Alv, ← Auv] at eqv
  have hS : d.S y ≠ 0 := (hd.positive y hy).ne'
  rw [inv_mul_eq_iff_eq_mul₀ hS] at equ eqv
  simp only [mul_one, mul_zero, add_zero, zero_add, zero_mul, one_mul] at equ eqv Alu Avu Alv Auv
  -- the radial combination
  rw [slope_I_eq hd hpos hδ, slope_eq_deriv hpos, slope_eq_deriv hpos]
  simp only [along]
  rw [R_eq_coord]
  set E := fderiv ℝ d.β y (1, 0, 0) + d.omega (ψ y.2) *
      (-y.2.2 * fderiv ℝ d.β y (0, 1, 0) + y.2.1 * fderiv ℝ d.β y (0, 0, 1)) -
    (deriv d.G (ψ y.2) + d.omega (ψ y.2) * (2 * d.J (ψ y.2) + 2 * ψ y.2 * deriv d.J (ψ y.2)) +
      deriv d.pPhys (ψ y.2) * d.S y) with hE
  have hq : 2 * ψ y.2 = y.2.1 ^ 2 + y.2.2 ^ 2 := by simp only [ψ, q]; ring
  have hEu : y.2.1 * E = 0 := by
    rw [hE]; linear_combination equ - d.omega (ψ y.2) * y.2.1 * deriv d.J (ψ y.2) * hq
  have hEv : y.2.2 * E = 0 := by
    rw [hE]; linear_combination eqv - d.omega (ψ y.2) * y.2.2 * deriv d.J (ψ y.2) * hq
  have hE0 : E = 0 := by
    have h2 : (2 * ψ y.2) * E = 0 := by
      rw [hq]; linear_combination y.2.1 * hEu + y.2.2 * hEv
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h (by positivity)
    · exact h
  linear_combination hE0

/-- The radial force equation on the whole disk, the axis by continuity. -/
public theorem force_balance_disk (hd : IsBoozerDisk U B p d) : ∀ y ∈ d.domain,
    along d.omega d.β y = BoozerDisk.slope d.G (ψ y.2) +
      d.omega (ψ y.2) * BoozerDisk.slope d.I (ψ y.2) +
      BoozerDisk.slope d.pPhys (ψ y.2) * d.S y := by
  intro y hy
  rcases (ψ_nonneg y.2).lt_or_eq with hpos | h0
  · exact force_off_axis hd hy hpos
  have hβs : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hz : y.2 = 0 := by
    have h2 : y.2.1 ^ 2 + y.2.2 ^ 2 = 0 := by
      have := h0.symm; simp only [ψ, q] at this; linarith
    have h3 : y.2.1 = 0 := by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]
    have h4 : y.2.2 = 0 := by nlinarith [sq_nonneg y.2.1, sq_nonneg y.2.2]
    exact Prod.ext h3 h4
  set E : ℝ × ℝ × ℝ → ℝ := fun y => along d.omega d.β y -
    (BoozerDisk.slope d.G (ψ y.2) + d.omega (ψ y.2) * BoozerDisk.slope d.I (ψ y.2) +
      BoozerDisk.slope d.pPhys (ψ y.2) * d.S y) with hEdef
  have hal : ContinuousOn (fun y => along d.omega d.β y) {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} :=
    (continuousOn_dl hβs).add
      ((contDiffOn_profile hd.smooth_speed).continuousOn.mul (continuousOn_R hβs))
  have hEc : ContinuousOn E {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} :=
    hal.sub ((((contDiffOn_profile (contDiffOn_slope hd.smooth_G)).continuousOn.add
      ((contDiffOn_profile hd.smooth_speed).continuousOn.mul
        (contDiffOn_profile (contDiffOn_slope hd.smooth_I)).continuousOn)).add
      ((contDiffOn_profile (contDiffOn_slope hd.smooth_pressure)).continuousOn.mul
        (S_smooth hd).continuousOn)))
  set c : ℝ → ℝ × ℝ × ℝ := fun t => (y.1, (t, 0)) with hcdef
  have hc : Continuous c := by fun_prop
  have hc0 : c 0 = y := by
    simp only [hcdef]; ext <;> simp [hz]
  have hyt : y ∈ {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := mem_domain.1 hy
  have hEcont : ContinuousAt (E ∘ c) 0 := by
    refine ContinuousAt.comp (g := E) ?_ hc.continuousAt
    rw [hc0]; exact hEc.continuousAt ((isOpen_tube d.δ).mem_nhds hyt)
  have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), c t ∈ {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    apply hc.continuousAt.preimage_mem_nhds
    rw [hc0]; exact (isOpen_tube d.δ).mem_nhds hyt
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), (E ∘ c) t = 0 := by
    filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with t ht htne
    have hpos : 0 < ψ (c t).2 := by
      simp only [hcdef, ψ, q]
      have : t ≠ 0 := htne
      positivity
    exact sub_eq_zero.2 (force_off_axis hd (mem_domain.2 ht) hpos)
  have h1 : Tendsto (E ∘ c) (𝓝[≠] 0) (𝓝 ((E ∘ c) 0)) := hEcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (E ∘ c) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun t ht => ht.symm)
  have h3 : E y = 0 := by
    have := tendsto_nhds_unique h1 h2
    simpa [Function.comp, hc0] using this
  exact sub_eq_zero.1 h3

end DiskRadial
end QS
