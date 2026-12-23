module

public import QS.Defs.DiskTransport
public import QS.Proofs.DiskRadialGauge
import QS.Proofs.DiskRadialBasic
import QS.Proofs.DiskRadialCalc
import QS.Proofs.DiskRadialPhysics
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! The coordinate vectors of the translated disk `shiftDisk d c V δ'` in terms of
those of `d`, at corresponding points. -/

namespace QS
namespace DiskRadial

open BoozerDisk Real Set Filter Topology
open scoped ContDiff

public theorem fderiv_apply_of_hasDerivAt_gen {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {y e : E} {c : F}
    (hf : DifferentiableAt ℝ f y) (h : HasDerivAt (fun t : ℝ => f (y + t • e)) c 0) :
    fderiv ℝ f y e = c := by
  have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
  have h2 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • e) := by
    simpa using hf.hasFDerivAt
  exact (h2.comp_hasDerivAt (0 : ℝ) hl).unique h

public theorem clm3_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℝ × ℝ × ℝ →L[ℝ] F) (a b c : ℝ) :
    L (a, b, c) = a • L (1, 0, 0) + b • L (0, 1, 0) + c • L (0, 0, 1) := by
  rw [show ((a, b, c) : ℝ × ℝ × ℝ) = a • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) +
      b • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + c • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by ext <;> simp,
    map_add, map_add, map_smul, map_smul, map_smul]

public theorem hasDerivAt_turn_comp {θ z₁ z₂ : ℝ → ℝ} {θ' a₁ a₂ t₀ : ℝ}
    (hθ : HasDerivAt θ θ' t₀) (h₁ : HasDerivAt z₁ a₁ t₀) (h₂ : HasDerivAt z₂ a₂ t₀) :
    HasDerivAt (fun t => turn (θ t) (z₁ t, z₂ t))
      (θ' * -(turn (θ t₀) (z₁ t₀, z₂ t₀)).2 + (turn (θ t₀) (a₁, a₂)).1,
        θ' * (turn (θ t₀) (z₁ t₀, z₂ t₀)).1 + (turn (θ t₀) (a₁, a₂)).2) t₀ := by
  have hc := (Real.hasDerivAt_cos (θ t₀)).comp t₀ hθ
  have hs := (Real.hasDerivAt_sin (θ t₀)).comp t₀ hθ
  have k1 := (hc.mul h₁).sub (hs.mul h₂)
  have k2 := (hs.mul h₁).add (hc.mul h₂)
  convert k1.prodMk k2 using 1
  all_goals first
    | (funext t; ext <;> simp only [turn, Function.comp_apply, Pi.mul_apply, Pi.sub_apply,
        Pi.add_apply])
    | (ext <;> simp only [turn, Function.comp_apply] <;> ring)

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk}

public theorem contDiffOn_unshift {c δ' : ℝ} {V : ℝ → ℝ} (hV : ContDiffOn ℝ ∞ V (Ico 0 δ')) :
    ContDiffOn ℝ ∞ (unshift c V) {y : ℝ × ℝ × ℝ | ψ y.2 < δ'} := by
  have h1 : ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => y.1 - V (ψ y.2)) {y | ψ y.2 < δ'} :=
    contDiff_fst.contDiffOn.sub (contDiffOn_profile hV)
  have hq : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => (-c * q y.2, y.2)) := by
    unfold q; fun_prop
  have h2 : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => turn (-c * q y.2) y.2) :=
    contDiff_turn.comp hq
  exact h1.prodMk h2.contDiffOn

public theorem differentiableAt_unshift {c : ℝ} {V : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hV : DifferentiableAt ℝ V (ψ y.2)) : DifferentiableAt ℝ (unshift c V) y := by
  have h1 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => y.1 - V (ψ y.2)) y :=
    differentiableAt_fst.sub (differentiableAt_profile3 hV)
  have hq : ContDiff ℝ ∞ (fun y : ℝ × ℝ × ℝ => (-c * q y.2, y.2)) := by
    unfold q; fun_prop
  have h2 : DifferentiableAt ℝ (fun y : ℝ × ℝ × ℝ => turn (-c * q y.2) y.2) y :=
    ((contDiff_turn.comp hq).differentiable (by simp)) y
  exact h1.prodMk h2

/-- The derivative of `Ψ` along a line. -/
public theorem hasDerivAt_unshift_line {c : ℝ} {V : ℝ → ℝ} {y : ℝ × ℝ × ℝ}
    (hV : DifferentiableAt ℝ V (ψ y.2)) (e : ℝ × ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => unshift c V (y + t • e))
      (e.1 - deriv V (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2),
        (-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * -(turn (-c * q y.2) y.2).2 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).1,
        (-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * (turn (-c * q y.2) y.2).1 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).2) 0 := by
  have hl : HasDerivAt (fun t : ℝ => (y + t • e).1) e.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const e.1).const_add y.1
  have h1 := hl.sub (hasDerivAt_profile_line hV e)
  have hθ : HasDerivAt (fun t : ℝ => -c * q (y + t • e).2)
      (-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) 0 := by
    have := (hasDerivAt_ψ_line y e).const_mul (-c * 2)
    convert this using 1
    · funext t; simp only [ψ]; ring
    · ring
  have h2 := hasDerivAt_turn_comp hθ (hasDerivAt_u_line y e) (hasDerivAt_v_line y e)
  have h := h1.prodMk h2
  convert h using 1
  · funext t
    rfl
  · simp

/-- The coordinate vectors of the translated disk. -/
public theorem shift_frame (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (_hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') (e : ℝ × ℝ × ℝ) :
    fderiv ℝ (shiftDisk d c V δ').X y e =
      (e.1 - deriv V (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2)) • d.Xl (unshift c V y) +
      ((-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * -(turn (-c * q y.2) y.2).2 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).1) • d.Xu (unshift c V y) +
      ((-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * (turn (-c * q y.2) y.2).1 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).2) • d.Xv (unshift c V y) := by
  have hVy := hVd (ψ y.2) ⟨ψ_nonneg _, hy⟩
  have hx : unshift c V y ∈ d.domain := by
    rw [mem_domain, ψ_unshift]; exact lt_of_lt_of_le hy hδδ
  have hXd : DifferentiableAt ℝ d.X (unshift c V y) :=
    (hd.smooth.differentiableOn (by simp)).differentiableAt ((isOpen_domain d).mem_nhds hx)
  have hcomp : DifferentiableAt ℝ (shiftDisk d c V δ').X y := by
    have h3 := hXd.comp y (differentiableAt_unshift (c := c) hVy)
    exact h3
  have hline : HasDerivAt (fun t : ℝ => (shiftDisk d c V δ').X (y + t • e))
      (fderiv ℝ d.X (unshift c V y) (e.1 - deriv V (ψ y.2) * (y.2.1 * e.2.1 + y.2.2 * e.2.2),
        (-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * -(turn (-c * q y.2) y.2).2 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).1,
        (-c * (2 * (y.2.1 * e.2.1 + y.2.2 * e.2.2))) * (turn (-c * q y.2) y.2).1 +
          (turn (-c * q y.2) (e.2.1, e.2.2)).2)) 0 := by
    have h2 : HasFDerivAt d.X (fderiv ℝ d.X (unshift c V y)) (unshift c V (y + (0 : ℝ) • e)) := by
      simpa using hXd.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) (hasDerivAt_unshift_line (c := c) hVy e)
    exact h3
  rw [fderiv_apply_of_hasDerivAt_gen hcomp hline, clm3_apply]
  rfl

/-! ### The three coordinate vectors -/

public theorem triple_combo (A B C : E3) (α a b α' a' b' : ℝ) :
    inner ℝ (α • C + a • A + b • B) (cross (α' • C + a' • A + b' • B) C) =
      (a * b' - b * a') * inner ℝ A (cross B C) := by
  simp only [inner_eq_coords, cross_coord0, cross_coord1, cross_coord2, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  ring

public theorem shift_Xl (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') :
    (shiftDisk d c V δ').Xl y = d.Xl (unshift c V y) := by
  show fderiv ℝ (shiftDisk d c V δ').X y (1, 0, 0) = _
  rw [shift_frame hd hδδ hV hVd hy]
  simp [turn]

public theorem shift_Xu (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') :
    (shiftDisk d c V δ').Xu y =
      (-(deriv V (ψ y.2) * y.2.1)) • d.Xl (unshift c V y) +
      (2 * c * y.2.1 * (sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) +
        cos (-c * q y.2)) • d.Xu (unshift c V y) +
      (sin (-c * q y.2) - 2 * c * y.2.1 * (cos (-c * q y.2) * y.2.1 -
        sin (-c * q y.2) * y.2.2)) • d.Xv (unshift c V y) := by
  show fderiv ℝ (shiftDisk d c V δ').X y (0, 1, 0) = _
  rw [shift_frame hd hδδ hV hVd hy]
  simp only [turn]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; ring)

public theorem shift_Xv (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') :
    (shiftDisk d c V δ').Xv y =
      (-(deriv V (ψ y.2) * y.2.2)) • d.Xl (unshift c V y) +
      (2 * c * y.2.2 * (sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) -
        sin (-c * q y.2)) • d.Xu (unshift c V y) +
      (cos (-c * q y.2) - 2 * c * y.2.2 * (cos (-c * q y.2) * y.2.1 -
        sin (-c * q y.2) * y.2.2)) • d.Xv (unshift c V y) := by
  show fderiv ℝ (shiftDisk d c V δ').X y (0, 0, 1) = _
  rw [shift_frame hd hδδ hV hVd hy]
  simp only [turn]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> (congr 1; ring)

/-- The change has unit Jacobian. -/
public theorem shift_S (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') :
    (shiftDisk d c V δ').S y = d.S (unshift c V y) := by
  show inner ℝ ((shiftDisk d c V δ').Xu y)
    (cross ((shiftDisk d c V δ').Xv y) ((shiftDisk d c V δ').Xl y)) = _
  rw [shift_Xu hd hδδ hV hVd hy, shift_Xv hd hδδ hV hVd hy, shift_Xl hd hδδ hV hVd hy,
    triple_combo]
  show _ = inner ℝ (d.Xu (unshift c V y)) (cross (d.Xv (unshift c V y)) (d.Xl (unshift c V y)))
  linear_combination inner ℝ (d.Xu (unshift c V y)) (cross (d.Xv (unshift c V y))
    (d.Xl (unshift c V y))) * sin_sq_add_cos_sq (-c * q y.2)

/-- The change preserves `∂_l + ω R`. -/
public theorem shift_W (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδδ : δ' ≤ d.δ) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) {y : ℝ × ℝ × ℝ} (hy : ψ y.2 < δ') :
    (shiftDisk d c V δ').W y = d.W (unshift c V y) := by
  show (shiftDisk d c V δ').Xl y + d.omega (ψ y.2) •
    (y.2.1 • (shiftDisk d c V δ').Xv y - y.2.2 • (shiftDisk d c V δ').Xu y) =
    d.Xl (unshift c V y) + d.omega (ψ (unshift c V y).2) •
      ((unshift c V y).2.1 • d.Xv (unshift c V y) - (unshift c V y).2.2 • d.Xu (unshift c V y))
  rw [shift_Xu hd hδδ hV hVd hy, shift_Xv hd hδδ hV hVd hy, shift_Xl hd hδδ hV hVd hy,
    ψ_unshift]
  show _ = d.Xl (unshift c V y) + d.omega (ψ y.2) •
      ((cos (-c * q y.2) * y.2.1 - sin (-c * q y.2) * y.2.2) • d.Xv (unshift c V y) -
        (sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) • d.Xu (unshift c V y))
  module

/-! ### The remaining fields -/

public theorem unshift_snd_inj {c : ℝ} {V : ℝ → ℝ} {y y' : ℝ × ℝ × ℝ} :
    (unshift c V y).2 = (unshift c V y').2 ↔ y.2 = y'.2 := by
  constructor
  · intro h
    have hq : q y.2 = q y'.2 := by rw [← q_unshift c V y, h, q_unshift]
    have back : ∀ x : ℝ × ℝ × ℝ, turn (c * q x.2) (unshift c V x).2 = x.2 := by
      intro x
      show turn (c * q x.2) (turn (-c * q x.2) x.2) = x.2
      rw [turn_turn, show c * q x.2 + -c * q x.2 = 0 by ring, turn_zero]
    rw [← back y, ← back y', h, hq]
  · intro h
    show turn (-c * q y.2) y.2 = turn (-c * q y'.2) y'.2
    rw [h]

public theorem ψ_origin : ψ (0 : ℝ × ℝ) = 0 := by simp [ψ, q]

public theorem shift_axis {c δ' : ℝ} {V : ℝ → ℝ} (hV0 : V 0 = 0) :
    (shiftDisk d c V δ').axis = d.axis := by
  funext l
  show d.X (unshift c V (l, 0)) = d.X (l, 0)
  congr 1
  simp [unshift, ψ_origin, hV0, turn_origin]

public theorem shift_linear_strength (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (z : ℝ × ℝ) : fderiv ℝ (shiftDisk d c V δ').b 0 z = z.1 := by
  have h0 : (0 : ℝ × ℝ) ∈ d.disk := by rw [mem_disk, ψ_origin]; exact hd.flux_pos
  have hb0 : DifferentiableAt ℝ d.b 0 :=
    (hd.smooth_strength.differentiableOn (by simp) 0 h0).differentiableAt
      ((isOpen_disk d).mem_nhds h0)
  have hq' : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (-c * q z, z)) := by unfold q; fun_prop
  have hTd : Differentiable ℝ (fun z : ℝ × ℝ => turn (-c * q z) z) :=
    (contDiff_turn.comp hq').differentiable (by simp)
  have hbd : DifferentiableAt ℝ d.b (turn (-c * q (0 : ℝ × ℝ)) 0) := by
    rw [turn_origin]; exact hb0
  have hdiff : DifferentiableAt ℝ (shiftDisk d c V δ').b 0 := by
    have h3 := DifferentiableAt.comp (g := d.b) (f := fun z : ℝ × ℝ => turn (-c * q z) z)
      (0 : ℝ × ℝ) hbd (hTd 0)
    exact h3
  have hθ : HasDerivAt (fun t : ℝ => -c * q ((0 : ℝ × ℝ) + t • z)) 0 0 := by
    have e1 : (fun t : ℝ => -c * q ((0 : ℝ × ℝ) + t • z)) = fun t => (-c * q z) * (t * t) := by
      funext t; simp only [q, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [e1]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul (-c * q z)
  have h1 : HasDerivAt (fun t : ℝ => ((0 : ℝ × ℝ) + t • z).1) z.1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.1
  have h2 : HasDerivAt (fun t : ℝ => ((0 : ℝ × ℝ) + t • z).2) z.2 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const z.2
  have hT : HasDerivAt (fun t : ℝ => turn (-c * q ((0 : ℝ × ℝ) + t • z)) ((0 : ℝ × ℝ) + t • z))
      z 0 := by
    have := hasDerivAt_turn_comp hθ h1 h2
    convert this using 1
    ext <;> simp [turn, q]
  have hb : HasFDerivAt d.b (fderiv ℝ d.b 0)
      (turn (-c * q ((0 : ℝ × ℝ) + (0 : ℝ) • z)) ((0 : ℝ × ℝ) + (0 : ℝ) • z)) := by
    simpa [turn_origin] using hb0.hasFDerivAt
  have h4 : HasDerivAt (fun t : ℝ => (shiftDisk d c V δ').b ((0 : ℝ × ℝ) + t • z))
      (fderiv ℝ d.b 0 z) 0 := by
    have h3 := HasFDerivAt.comp_hasDerivAt (l := d.b)
      (f := fun t : ℝ => turn (-c * q ((0 : ℝ × ℝ) + t • z)) ((0 : ℝ × ℝ) + t • z)) (0 : ℝ) hb hT
    exact h3
  rw [fderiv_apply_of_hasDerivAt_gen hdiff h4, hd.linear_strength]

/-- The translated disk is again a normalized Boozer disk of the same equilibrium:
the coordinate change has unit Jacobian, preserves `∂_l + ω R` and transforms the covariant
pairings as `G dl + I dθ + β dψ` does. -/
public theorem shift_isBoozerDisk (hd : IsBoozerDisk U B p d) {c δ' : ℝ} {V : ℝ → ℝ}
    (hδ' : 0 < δ') (hδδ : δ' ≤ d.δ) (hV0 : V 0 = 0) (hV : ContDiffOn ℝ ∞ V (Ico 0 δ'))
    (hVd : ∀ h ∈ Ico 0 δ', DifferentiableAt ℝ V h) :
    IsBoozerDisk U B p (shiftDisk d c V δ') := by
  have hsub : Ico 0 δ' ⊆ Ico 0 d.δ := Ico_subset_Ico_right hδδ
  have hdom : ∀ {y : ℝ × ℝ × ℝ}, y ∈ (shiftDisk d c V δ').domain → ψ y.2 < δ' :=
    fun hy => mem_domain.1 hy
  have hmaps : ∀ {y : ℝ × ℝ × ℝ}, ψ y.2 < δ' → unshift c V y ∈ d.domain := by
    intro y hy
    rw [mem_domain, ψ_unshift]; exact lt_of_lt_of_le hy hδδ
  have hβs : ContDiffOn ℝ ∞ d.β {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth_radial
  have hXs : ContDiffOn ℝ ∞ d.X {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    rw [← domain_eq]; exact hd.smooth
  have hmaps' : MapsTo (unshift c V) {y : ℝ × ℝ × ℝ | ψ y.2 < δ'}
      {y : ℝ × ℝ × ℝ | ψ y.2 < d.δ} := by
    intro y hy
    show ψ (unshift c V y).2 < d.δ
    rw [ψ_unshift]; exact lt_of_lt_of_le hy hδδ
  have hq' : ContDiff ℝ ∞ (fun z : ℝ × ℝ => (-c * q z, z)) := by unfold q; fun_prop
  have hslope : ∀ {y : ℝ × ℝ × ℝ}, ψ y.2 < δ' →
      BoozerDisk.slope V (ψ y.2) = deriv V (ψ y.2) := fun hy =>
    slope_of_hasDerivAt (ψ_nonneg _) (hVd _ ⟨ψ_nonneg _, hy⟩).hasDerivAt
  have hI : ∀ {y : ℝ × ℝ × ℝ}, ψ y.2 < δ' →
      d.I (ψ y.2) = 2 * ψ y.2 * d.J (ψ y.2) := fun hy =>
    hd.angular_factor _ ⟨ψ_nonneg _, lt_of_lt_of_le hy hδδ⟩
  have hP : ∀ y : ℝ × ℝ × ℝ, 2 * ψ y.2 = y.2.1 ^ 2 + y.2.2 ^ 2 := fun y => by
    simp only [ψ, q]; ring
  have hax := shift_axis (d := d) (c := c) (δ' := δ') hV0
  exact {
    equilibrium := hd.equilibrium
    flux_pos := hδ'
    g_pos := hd.g_pos
    smooth := by
      rw [domain_eq]
      exact hXs.comp (contDiffOn_unshift hV) hmaps'
    image := by
      rintro x ⟨y, hy, rfl⟩
      exact hd.image ⟨unshift c V y, hmaps (hdom hy), rfl⟩
    fibers := by
      intro y hy y' hy'
      show d.X (unshift c V y) = d.X (unshift c V y') ↔
        y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period
      rw [hd.fibers _ (hmaps (hdom hy)) _ (hmaps (hdom hy')), unshift_snd_inj]
      constructor
      · rintro ⟨h2, a, ha⟩
        refine ⟨h2, a, ?_⟩
        rw [← ha]
        show _ = (y.1 - V (ψ y.2)) - (y'.1 - V (ψ y'.2))
        rw [h2]; ring
      · rintro ⟨h2, a, ha⟩
        refine ⟨h2, a, ?_⟩
        rw [← ha]
        show (y.1 - V (ψ y.2)) - (y'.1 - V (ψ y'.2)) = _
        rw [h2]; ring
    positive := by
      intro y hy
      rw [shift_S hd hδδ hV hVd (hdom hy)]
      exact hd.positive _ (hmaps (hdom hy))
    closed_axis := by rw [hax]; exact hd.closed_axis
    smooth_axis := by rw [hax]; exact hd.smooth_axis
    unit_speed := by rw [hax]; exact hd.unit_speed
    curvature_pos := by rw [hax]; exact hd.curvature_pos
    smooth_strength := by
      refine hd.smooth_strength.comp (contDiff_turn.comp hq').contDiffOn ?_
      intro z hz
      show ψ (turn (-c * q z) z) < d.δ
      rw [ψ_turn]; exact lt_of_lt_of_le hz hδδ
    strength_pos := by
      intro z hz
      apply hd.strength_pos
      show ψ (turn (-c * q z) z) < d.δ
      rw [ψ_turn]; exact lt_of_lt_of_le hz hδδ
    axial_strength := by
      show d.b (turn (-c * q (0 : ℝ × ℝ)) 0) = 1
      rw [turn_origin]; exact hd.axial_strength
    linear_strength := shift_linear_strength hd
    smooth_radial := by
      rw [domain_eq]
      show ContDiffOn ℝ ∞ (fun y : ℝ × ℝ × ℝ => d.β (unshift c V y) - 2 * c * d.I (ψ y.2) -
        d.G (ψ y.2) * BoozerDisk.slope V (ψ y.2)) {y : ℝ × ℝ × ℝ | ψ y.2 < δ'}
      exact ((hβs.comp (contDiffOn_unshift hV) hmaps').sub
        (contDiffOn_const.mul (contDiffOn_profile (hd.smooth_I.mono hsub)))).sub
        ((contDiffOn_profile (hd.smooth_G.mono hsub)).mul
          (contDiffOn_profile (contDiffOn_slope hV)))
    periodic := by
      intro z hz l
      have hw : turn (-c * q z) z ∈ d.disk := by
        rw [mem_disk, ψ_turn]; exact lt_of_lt_of_le hz hδδ
      have h := hd.periodic _ hw (l - V (ψ z))
      simp only [period] at h
      show d.β (l + 2 * π * d.g - V (ψ z), turn (-c * q z) z) - 2 * c * d.I (ψ z) -
          d.G (ψ z) * BoozerDisk.slope V (ψ z) =
        d.β (l - V (ψ z), turn (-c * q z) z) - 2 * c * d.I (ψ z) -
          d.G (ψ z) * BoozerDisk.slope V (ψ z)
      rw [show l + 2 * π * d.g - V (ψ z) = l - V (ψ z) + 2 * π * d.g by ring, h]
    smooth_G := hd.smooth_G.mono hsub
    smooth_I := hd.smooth_I.mono hsub
    smooth_J := hd.smooth_J.mono hsub
    smooth_speed := hd.smooth_speed.mono hsub
    smooth_pressure := hd.smooth_pressure.mono hsub
    longitudinal_unit := hd.longitudinal_unit
    angular_zero := hd.angular_zero
    angular_factor := fun h hh => hd.angular_factor h (hsub hh)
    transverse := fun h hh => hd.transverse h (hsub hh)
    n_ne_zero := hd.n_ne_zero
    strength := by
      intro y hy
      exact hd.strength _ (hmaps (hdom hy))
    pressure := by
      intro y hy
      show p (d.X (unshift c V y)) = d.pPhys (ψ y.2)
      rw [hd.pressure _ (hmaps (hdom hy)), ψ_unshift]
    contravariant := by
      intro y hy
      show B (d.X (unshift c V y)) = _
      rw [hd.contravariant _ (hmaps (hdom hy)), shift_S hd hδδ hV hVd (hdom hy),
        shift_W hd hδδ hV hVd (hdom hy)]
    jacobian := by
      intro y hy
      have hj : d.S (unshift c V y) = (d.G (ψ (unshift c V y).2) +
          d.omega (ψ (unshift c V y).2) * d.I (ψ (unshift c V y).2)) /
          d.b (unshift c V y).2 ^ 2 := hd.jacobian _ (hmaps (hdom hy))
      show (shiftDisk d c V δ').S y = (d.G (ψ y.2) + d.omega (ψ y.2) * d.I (ψ y.2)) /
        d.b (unshift c V y).2 ^ 2
      rw [shift_S hd hδδ hV hVd (hdom hy), hj, ψ_unshift]
    longitudinal := by
      intro y hy
      show inner ℝ (B (d.X (unshift c V y))) ((shiftDisk d c V δ').Xl y) = d.G (ψ y.2)
      rw [shift_Xl hd hδδ hV hVd (hdom hy), hd.longitudinal _ (hmaps (hdom hy)), ψ_unshift]
    covariant_u := by
      intro y hy
      have hy' := hdom hy
      have hY := hmaps hy'
      show inner ℝ (B (d.X (unshift c V y))) ((shiftDisk d c V δ').Xu y) =
        y.2.1 * (d.β (unshift c V y) - 2 * c * d.I (ψ y.2) -
          d.G (ψ y.2) * BoozerDisk.slope V (ψ y.2)) - y.2.2 * d.J (ψ y.2)
      rw [shift_Xu hd hδδ hV hVd hy', inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hd.longitudinal _ hY,
        hd.covariant_u _ hY, hd.covariant_v _ hY, ψ_unshift, hslope hy', hI hy']
      show _ * d.G (ψ y.2) +
        _ * ((cos (-c * q y.2) * y.2.1 - sin (-c * q y.2) * y.2.2) * d.β (unshift c V y) -
          (sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) * d.J (ψ y.2)) +
        _ * ((sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) * d.β (unshift c V y) +
          (cos (-c * q y.2) * y.2.1 - sin (-c * q y.2) * y.2.2) * d.J (ψ y.2)) = _
      linear_combination (d.β (unshift c V y) * y.2.1 - d.J (ψ y.2) *
          (2 * c * y.2.1 * (y.2.1 ^ 2 + y.2.2 ^ 2) + y.2.2)) * sin_sq_add_cos_sq (-c * q y.2) +
        2 * c * y.2.1 * d.J (ψ y.2) * hP y
    covariant_v := by
      intro y hy
      have hy' := hdom hy
      have hY := hmaps hy'
      show inner ℝ (B (d.X (unshift c V y))) ((shiftDisk d c V δ').Xv y) =
        y.2.2 * (d.β (unshift c V y) - 2 * c * d.I (ψ y.2) -
          d.G (ψ y.2) * BoozerDisk.slope V (ψ y.2)) + y.2.1 * d.J (ψ y.2)
      rw [shift_Xv hd hδδ hV hVd hy', inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, real_inner_smul_right, hd.longitudinal _ hY,
        hd.covariant_u _ hY, hd.covariant_v _ hY, ψ_unshift, hslope hy', hI hy']
      show _ * d.G (ψ y.2) +
        _ * ((cos (-c * q y.2) * y.2.1 - sin (-c * q y.2) * y.2.2) * d.β (unshift c V y) -
          (sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) * d.J (ψ y.2)) +
        _ * ((sin (-c * q y.2) * y.2.1 + cos (-c * q y.2) * y.2.2) * d.β (unshift c V y) +
          (cos (-c * q y.2) * y.2.1 - sin (-c * q y.2) * y.2.2) * d.J (ψ y.2)) = _
      linear_combination (d.β (unshift c V y) * y.2.2 + d.J (ψ y.2) *
          (y.2.1 - 2 * c * y.2.2 * (y.2.1 ^ 2 + y.2.2 ^ 2))) * sin_sq_add_cos_sq (-c * q y.2) +
        2 * c * y.2.2 * d.J (ψ y.2) * hP y }

end DiskRadial
end QS
