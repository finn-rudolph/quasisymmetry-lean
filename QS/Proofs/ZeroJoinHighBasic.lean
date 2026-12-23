module

public import QS.Proofs.ZeroJoinHighCurve
import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The first two tests for `ZeroPairingJoin` and the isodynamic joins at any pairing. The inputs are
`max_point`, `T_Lam` (`T Λ = 2 b² H / ρ`) and `beta_ne` (`β = k - η z` does not vanish
identically on the join).

The proof of `beta_ne` uses the second derivative of `|y - o|²` along a field line through a
farthest point of the join. There `y - o` is normal, `⟨N, D B [B]⟩ = b² β` (`N_dstar`, a frame
identity), so `β ≡ 0` would make the second derivative `2 |B|² > 0` at a maximum. -/

@[expose] public section

namespace QS.Meridian.High

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

section Calculus

variable {W : E3 → E3} {u v : E3 → ℝ} {x : E3}

theorem along_mul (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    along W (u * v) x = along W u x * v x + u x * along W v x := by
  unfold along
  rw [fderiv_mul hu hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

theorem along_add (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    along W (u + v) x = along W u x + along W v x := by
  unfold along
  rw [fderiv_add hu hv]
  rfl

theorem along_one : along W (1 : E3 → ℝ) x = 0 := by
  unfold along
  rw [show (1 : E3 → ℝ) = fun _ => (1:ℝ) from rfl, fderiv_const_apply]
  rfl

theorem along_congr (h : u =ᶠ[𝓝 x] v) : along W u x = along W v x := by
  unfold along
  rw [h.fderiv_eq]

end Calculus

namespace Join

variable {b : Join A₀} {x y : E3} {u v : E3 → ℝ}

/-- At a minimum, the same. -/
theorem min_point (hu : ContDiffOn ℝ ∞ u b.U) (hx : x ∈ b.S) (hm : IsMinOn u b.S x) :
    along b.f.T u x = 0 := by
  have h := max_point (u := -u) hu.neg hx (fun y hy => by
    simp only [Set.mem_ofPred_eq, Pi.neg_apply, neg_le_neg_iff]; exact hm hy)
  unfold along at h ⊢
  rw [fderiv_neg] at h
  simpa using h

/-- The normal component of `D star [star]` is `b² β`. -/
theorem N_dstar (hx : x ∈ b.U) :
    inner ℝ (fderiv ℝ b.f.star x (b.f.star x)) (b.f.N x) =
      b.f.b x ^ 2 * (terms b.f).β x := by
  have hb := b.reg.diff b.reg.smooth_b hx
  have hT := b.reg.diff b.reg.smooth_T hx
  have hw := b.reg.diff b.reg.smooth_omega hx
  have hR : DifferentiableAt ℝ b.f.R x := (b.f.smooth_R.differentiable (by simp)) x
  have hP : DifferentiableAt ℝ b.f.P x := b.reg.diff b.reg.smooth_P hx
  have e1 : fderiv ℝ b.f.star x = b.f.b x • fderiv ℝ b.f.P x +
      (fderiv ℝ b.f.b x).smulRight (b.f.P x) := fderiv_smul hb hP
  have e2 : fderiv ℝ b.f.P x = fderiv ℝ b.f.T x + (b.f.pitch x • fderiv ℝ b.f.R x +
      (fderiv ℝ b.f.pitch x).smulRight (b.f.R x)) := by
    change fderiv ℝ (b.f.T + b.f.pitch • b.f.R) x = _
    rw [fderiv_add hT (hw.smul hR), fderiv_smul hw hR]
  have hPN : inner ℝ (b.f.P x) (b.f.N x) = 0 := by
    rw [Meridian.P, inner_add_left, inner_smul_left, Meridian.TN, real_inner_comm, b.reg.NR hx]
    simp
  have hRN : inner ℝ (b.f.R x) (b.f.N x) = 0 := by rw [real_inner_comm]; exact b.reg.NR hx
  have hDR : inner ℝ (fderiv ℝ b.f.R x (b.f.star x)) (b.f.N x) =
      -(b.f.b x * b.f.pitch x * (b.f.ρ x ^ 2 * b.f.z x)) := by
    rw [Meridian.star, Meridian.P, map_smul, map_add, map_smul, b.reg.dR_R hx, inner_smul_left,
      inner_add_left, inner_smul_left, b.reg.dR_T_N hx, inner_sub_left, inner_smul_left,
      inner_smul_left, Meridian.TN, real_inner_self_eq_norm_sq, b.reg.norm_N hx]
    simp only [RCLike.conj_to_real]
    ring
  have hDT := Path.dT_star hx
  have hpl : b.f.pitch x * b.f.ρ x ^ 2 = b.f.L x := by
    have := (b.reg.rho_pos hx).ne'
    unfold Meridian.pitch
    field_simp
  rw [e1, e2]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real,
    hPN, hRN, hDT, hDR]
  simp only [terms, Pi.sub_apply, Pi.mul_apply, Meridian.η]
  linear_combination (-(b.f.b x ^ 2 * b.f.pitch x * b.f.z x)) * hpl

/-- The derivative of `|y - o|²`. -/
theorem dist_deriv (y w : E3) :
    fderiv ℝ (fun y : E3 => inner ℝ (y - b.o) (y - b.o)) y w =
      2 * inner ℝ (y - b.o) w := by
  have h1 : DifferentiableAt ℝ (fun y : E3 => y - b.o) y := differentiableAt_id.sub_const _
  rw [fderiv_inner_apply ℝ h1 h1, fderiv_sub_const, fderiv_fun_id, ContinuousLinearMap.id_apply,
    real_inner_comm w]
  ring

/-- `β = k - η z` does not vanish on all of the join. -/
theorem beta_ne (hx : x ∈ b.S) : ¬ EqOn (terms b.f).β 0 b.S := by
  intro hβ
  set o := b.o
  let u : E3 → ℝ := fun y => inner ℝ (y - o) (y - o)
  have hu : ContDiff ℝ ∞ u := (contDiff_id.sub contDiff_const).inner ℝ
    (contDiff_id.sub contDiff_const)
  obtain ⟨y,hy,hm⟩ := b.compact.exists_isMaxOn ⟨x,hx⟩ hu.continuous.continuousOn
  have hyU := b.inside hy
  -- `y - o` is normal at a farthest point
  have hT : inner ℝ (y - o) (b.f.T y) = 0 := by
    have h := max_point hu.contDiffOn hy hm
    unfold along at h
    rw [dist_deriv] at h
    linarith
  have hE : inner ℝ (y - o) (b.f.E y) = 0 := by
    rw [Meridian.E, inner_smul_right, real_inner_comm]
    change _ * inner ℝ (cross b.f.e (y - o)) (y - o) = 0
    rw [inner_cross_self_right, mul_zero]
  have hy' : y - o = inner ℝ (y - o) (b.f.N y) • b.f.N y := by
    have h := b.reg.expand hyU (y - o)
    rw [hT, hE, zero_smul, zero_smul, zero_add, add_zero] at h
    exact h
  -- the field line through `y`
  obtain ⟨p,_,_,_,h₀,_⟩ := path hy hy
  have hV := b.setting.band.equilibrium
  have hBd : ∀ t, DifferentiableAt ℝ b.B (p.γ t) := fun t =>
    (hV.field_smooth.differentiableOn (by simp)).differentiableAt
      (hV.isOpen.mem_nhds (p.stays t).1)
  let h : ℝ → ℝ := fun t => u (p.γ t)
  let g : ℝ → ℝ := fun t => inner ℝ (p.γ t - o) (b.B (p.γ t))
  have hh : ∀ t, HasDerivAt h (2 * g t) t := by
    intro t
    have := (hu.differentiable (by simp) (p.γ t)).hasFDerivAt.comp_hasDerivAt t (p.velocity t)
    rwa [dist_deriv] at this
  have hg : HasDerivAt g (inner ℝ (y - o) (fderiv ℝ b.B y (b.B y)) +
      inner ℝ (b.B y) (b.B y)) 0 := by
    have h1 := (p.velocity 0).sub_const o
    have h2 := (hBd 0).hasFDerivAt.comp_hasDerivAt (0:ℝ) (p.velocity 0)
    have := h1.inner ℝ h2
    simp only [Function.comp_apply] at this
    rw [h₀] at this
    exact this
  have hdh : deriv h = fun t => 2 * g t := funext fun t => (hh t).deriv
  -- `D B = D star` at `y`
  have hDB : fderiv ℝ b.B y = fderiv ℝ b.f.star y := by
    ext1 w
    have he := congrArg (fun L => L (fun _ => w)) (b.jets y hy 1).2
    simp only [iteratedFDeriv_one_apply] at he
    exact he
  have hzero : inner ℝ (y - o) (fderiv ℝ b.B y (b.B y)) = 0 := by
    rw [hDB, field hy, hy', inner_smul_left,
      real_inner_comm (fderiv ℝ b.f.star y (b.f.star y)), N_dstar hyU, hβ hy]
    simp
  have hpos : deriv (deriv h) 0 > 0 := by
    rw [hdh]
    have : deriv (fun t => 2 * g t) 0 = 2 * (inner ℝ (y - o) (fderiv ℝ b.B y (b.B y)) +
        inner ℝ (b.B y) (b.B y)) := (hg.const_mul 2).deriv
    rw [this, hzero, zero_add, real_inner_self_eq_norm_sq]
    have := norm_pos_iff.mpr (hV.nonzero _ hy.1)
    positivity
  have hmax : IsLocalMax h 0 :=
    Eventually.of_forall fun t => by
      simp only [h, h₀]; exact hm (p.stays t)
  have hd0 : deriv h 0 = 0 := hmax.deriv_eq_zero
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hd0 (hh 0).continuousAt
  have hev : h =ᶠ[𝓝 0] fun _ => h 0 :=
    (hmin.and hmax).mono fun t ht => le_antisymm ht.2 ht.1
  have h2 := hev.deriv.deriv_eq
  simp only [deriv_const', deriv_const] at h2
  rw [h2] at hpos
  exact lt_irrefl _ hpos

/-- The squared strength of the reference, `Λ = b² (1 + η)`. -/
abbrev Lam (b : Join A₀) : E3 → ℝ := b.f.b ^ 2 * (1 + b.f.η)

theorem inv_Lam : Inv b.f b.U (Lam b) := by
  have h := invariants b.reg
  have hb : Inv b.f b.U b.f.b := ⟨b.reg.smooth_b,fun _ hx => b.reg.inv_b hx⟩
  have hη : Inv b.f b.U b.f.η :=
    (⟨b.reg.smooth_L,fun _ hx => b.reg.inv_L hx⟩ : Inv b.f b.U b.f.L).mul
      ⟨b.reg.smooth_omega,fun _ hx => b.reg.inv_pitch hx⟩
  rw [Lam, sq]
  exact (hb.mul hb).mul (Inv.one.add hη)

/-- `T η = -2 η (g + t)`. -/
theorem T_eta (hx : x ∈ b.U) :
    along b.f.T b.f.η x = -2 * b.f.η x * (b.f.g x + b.f.t x) := by
  have hρ := (b.reg.rho_pos hx).ne'
  have hbp := (b.reg.b_pos hx).ne'
  have hL := b.reg.diff b.reg.smooth_L hx
  have hr := b.reg.diff b.reg.smooth_rho hx
  have hη := b.reg.diff b.reg.smooth_eta hx
  have he : b.f.η * (b.f.ρ * b.f.ρ) =ᶠ[𝓝 x] b.f.L * b.f.L :=
    Filter.eventually_of_mem (b.reg.isOpen.mem_nhds hx) fun y hy => by
      have := (b.reg.rho_pos hy).ne'
      simp only [Pi.mul_apply, Meridian.η, Meridian.pitch]
      field_simp
  have h1 := along_congr (W := b.f.T) he
  rw [along_mul hη (hr.mul hr), along_mul hr hr, along_mul hL hL,
    TL b.reg hx] at h1
  have htr : along b.f.T b.f.ρ x = b.f.t x * b.f.ρ x := by
    unfold Meridian.t along
    field_simp
  rw [htr] at h1
  simp only [Pi.mul_apply] at h1
  have hLL : b.f.L x * b.f.L x = b.f.η x * (b.f.ρ x * b.f.ρ x) := by
    simp only [Meridian.η, Meridian.pitch]
    field_simp
  have hρ2 : b.f.ρ x * b.f.ρ x ≠ 0 := mul_ne_zero hρ hρ
  apply mul_right_cancel₀ hρ2
  linear_combination h1 - 2 * b.f.g x * hLL

/-- `T Λ = 2 b² (g - η t)`, so `2 b² H = ρ T Λ`. -/
theorem T_Lam (hx : x ∈ b.U) :
    along b.f.T (Lam b) x = 2 * b.f.b x ^ 2 * (b.f.g x - b.f.η x * b.f.t x) := by
  have hb := b.reg.diff b.reg.smooth_b hx
  have hη := b.reg.diff b.reg.smooth_eta hx
  have hbp := (b.reg.b_pos hx).ne'
  have h1 : DifferentiableAt ℝ (1 + b.f.η) x := (differentiableAt_const (1:ℝ)).add hη
  have h0 : DifferentiableAt ℝ (1 : E3 → ℝ) x := differentiableAt_const (1:ℝ)
  rw [Lam, sq, along_mul (hb.mul hb) h1, along_mul hb hb, along_add h0 hη,
    along_one, T_eta hx]
  have htb : along b.f.T b.f.b x = b.f.g x * b.f.b x := by
    unfold Meridian.g along
    field_simp
  rw [htb]
  simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply]
  ring

/-- `H = 0` on an isodynamic join. -/
theorem H_zero {r : ℝ} (hΛ : ∀ y ∈ b.S, Lam b y = r) (hy : y ∈ b.S) : (terms b.f).H y = 0 := by
  have h := tangent_const (b := b) (inv_Lam (b := b)).smooth hΛ y hy
  rw [T_Lam (b.inside hy)] at h
  have hbp := (b.reg.b_pos (b.inside hy)).ne'
  have h2 : b.f.g y - b.f.η y * b.f.t y = 0 := by
    have : 2 * b.f.b y ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.mp h).resolve_left this
  simp only [terms, Pi.mul_apply, Pi.sub_apply, h2, mul_zero]

theorem eta_nonneg (_hx : x ∈ b.U) : 0 ≤ b.f.η x := by
  have : b.f.η x = b.f.L x ^ 2 / b.f.ρ x ^ 2 := by
    simp only [Meridian.η, Meridian.pitch]; ring
  rw [this]; positivity

/-- `J = (1 + η) β` on `U` (`J_factor'`). -/
theorem J_factor (hx : x ∈ b.U) : (terms b.f).J x = (1 + b.f.η x) * (terms b.f).β x := by
  have h := b.reg.ell_mul_b_rho hx
  have hβ : (terms b.f).β x = b.f.k x - b.f.η x * b.f.z x := rfl
  rw [Data.J, Pi.mul_apply, Pi.mul_apply, hβ]
  simp only [terms, Pi.neg_apply, Pi.mul_apply, Pi.add_apply, Pi.one_apply]
  linear_combination ((1 + b.f.η x) * (b.f.k x - b.f.η x * b.f.z x)) * h

/-- At zero pairing `A = 0`. On an isodynamic torus `H = 0`. Both imply
the same vanishing `γ = A H c = 0` needed for the second pivot. -/
theorem gamma_zero (b : Join 0) : EqOn (terms b.f).γ 0 b.S := by
  intro x hx
  simp only [Data.γ, Pi.mul_apply, terms, pair hx, zero_mul, Pi.zero_apply]

theorem gamma_zero_of_constant {r : ℝ} (hΛ : ∀ y ∈ b.S, Lam b y = r) :
    EqOn (terms b.f).γ 0 b.S := by
  intro x hx
  rw [Data.γ, Pi.mul_apply, Pi.mul_apply, H_zero hΛ hx, mul_zero, zero_mul, Pi.zero_apply]

theorem delta_eq (hγ : EqOn (terms b.f).γ 0 b.S) (hx : x ∈ b.S) :
    (terms b.f).Δ x = (1 + b.f.η x) * (terms b.f).β x * (terms b.f).β x := by
  simp only [Data.Δ, Pi.sub_apply, Pi.mul_apply, J_factor (b.inside hx), hγ hx, Pi.zero_apply]
  ring

variable (b)

theorem trace_J : b.Trace (terms b.f).J :=
  have h := invariants b.reg
  ((Trace.const 1).add b.trace_eta |>.mul b.trace_beta).congr ((h.ci.mul h.β).mul h.f₀)
    fun _ hy => (J_factor (b.inside hy)).symm

theorem trace_delta (hγ : EqOn (terms b.f).γ 0 b.S) : b.Trace (terms b.f).Δ := by
  have h := invariants b.reg
  have hi := (h.A.mul h.H).mul h.c
  exact (b.trace_J.mul b.trace_beta).congr
    ((h.β.mul b.trace_J.toInv).sub ((hi.mul hi).mul h.B)) fun y hy => by
      rw [Pi.mul_apply, J_factor (b.inside hy), delta_eq hγ hy]

variable {b}

theorem J_nonzero (hx : x ∈ b.S) : ¬ EqOn (terms b.f).J 0 b.S := by
  intro hz
  apply beta_ne hx
  intro y hy
  have h := (J_factor (b.inside hy)).symm.trans (hz hy)
  have h1 : 1 + b.f.η y ≠ 0 := by linarith [eta_nonneg (b := b) (b.inside hy)]
  exact (mul_eq_zero.mp h).resolve_left h1

theorem delta_nonzero (hγ : EqOn (terms b.f).γ 0 b.S) (hx : x ∈ b.S) :
    ¬ EqOn (terms b.f).Δ 0 b.S := by
  intro hz
  apply beta_ne hx
  intro y hy
  have h := (delta_eq hγ hy).symm.trans (hz hy)
  have h1 : 1 + b.f.η y ≠ 0 := by linarith [eta_nonneg (b := b) (b.inside hy)]
  rw [mul_assoc] at h
  exact mul_self_eq_zero.mp ((mul_eq_zero.mp h).resolve_left h1)

theorem J_visible (hx : x ∈ b.S) : Visible b.f x (terms b.f).J :=
  visible b.trace_J hx (J_nonzero hx)

theorem delta_visible_of_gamma (hγ : EqOn (terms b.f).γ 0 b.S) (hx : x ∈ b.S) :
    Visible b.f x (terms b.f).Δ :=
  visible (b.trace_delta hγ) hx (delta_nonzero hγ hx)

theorem delta_visible {b : Join 0} (hx : x ∈ b.S) : Visible b.f x (terms b.f).Δ :=
  delta_visible_of_gamma b.gamma_zero hx

theorem delta_visible_of_constant {r : ℝ} (hΛ : ∀ y ∈ b.S, Lam b y = r) (hx : x ∈ b.S) :
    Visible b.f x (terms b.f).Δ :=
  delta_visible_of_gamma (gamma_zero_of_constant hΛ) hx

end Join
end
end QS.Meridian.High
