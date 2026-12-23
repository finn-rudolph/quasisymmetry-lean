module

public import QS.Proofs.InnerProfile
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Module

/-! # The Jacobian of two Fourier coordinates (steps C5.1 and C5.2)

Let `c = c_l = u + iv` and `w = u² + v²` (`rad`). Along the field
`B(u) = -2bFv` and `B(v) = 2bFu` with `b = πl/T` (step C1.3). The Jacobian
is

  `j = (∇u × ∇v) · B / |B|²`   (`jac`).

Step C5.1: `∇u × ∇v = j B + b ∇w × B`. Step C5.2: `j` is an invariant. On a
surface of the interval the direction of symmetry `K` annihilates `u` and
`v`, so `(∇u × ∇v) × K = 0`. With step C5.1 and `∇w` a multiple of `∇s`
this determines `j` in terms of quantities that are constant on the
surface.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology Analytic JointBoozer
open scoped ContDiff

variable {U Γ C V G : Set E3} {B : E3 → E3} {p s m u v T : E3 → ℝ} {D : ℕ → Set E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {l : ℤ} {x : E3}

/-- The squared modulus `w = u² + v²`. -/
noncomputable def rad (u v : E3 → ℝ) (x : E3) := u x ^ 2 + v x ^ 2

/-- The Jacobian `j = (∇u × ∇v) · B/|B|²`. -/
noncomputable def jac (B : E3 → E3) (u v : E3 → ℝ) (x : E3) :=
  inner ℝ (cross (gradient u x) (gradient v x)) (B x) / ‖B x‖ ^ 2

/-- `∇w = 2u ∇u + 2v ∇v`. -/
theorem grad_rad (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    gradient (rad u v) x = (2 * u x) • gradient u x + (2 * v x) • gradient v x := by
  apply ext_inner_right ℝ
  intro z
  rw [← fderiv_eq_inner_gradient, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    ← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient]
  unfold rad
  rw [show (fun y => u y ^ 2 + v y ^ 2) = (u*u + v*v) by funext; simp [sq],
    fderiv_add (hu.mul hu) (hv.mul hv), fderiv_mul hu hu, fderiv_mul hv hv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- A pair of Fourier coordinates: analytic functions `u, v` on the solid
that rotate along the field, `B(u) = -2bFv` and `B(v) = 2bFu`, with an
invariant rate `b` and invariant `u² + v²`, and that are annihilated on
each surface of the interval by a frame field with nonzero transverse
part. The real and imaginary part of a Fourier coefficient are such a
pair. -/
structure Pair (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ)
    (u v b : E3 → ℝ) : Prop where
  left : AnalyticOnNhd ℝ u U
  right : AnalyticOnNhd ℝ v U
  rate : Inv U Γ s I b
  radius : Inv U Γ s I (rad u v)
  turn : ∀ x ∈ U, fderiv ℝ u x (B x) = -(2 * b x * ‖B x‖ ^ 2 * v x) ∧
    fderiv ℝ v x (B x) = 2 * b x * ‖B x‖ ^ 2 * u x
  kill : ∀ t ∈ I, ∃ A a : ℝ, a ≠ 0 ∧ ∀ x ∈ leaf (U \ Γ) s t,
    fderiv ℝ u x (frameField B s A a x) = 0 ∧ fderiv ℝ v x (frameField B s A a x) = 0

variable {b : E3 → ℝ}

/-- Interchanging `u` and `v` changes the sign of the rate. -/
theorem Pair.flip (h : Pair U Γ B s I u v b) : Pair U Γ B s I v u (-b) where
  left := h.right
  right := h.left
  rate := ⟨fun x hx => (h.rate.1 x hx).neg,
    fun t ht x hx y hy => congrArg Neg.neg (h.rate.2 t ht x hx y hy)⟩
  radius := by
    rw [show rad v u = rad u v by funext z; exact add_comm _ _]
    exact h.radius
  turn x hx := by simp only [(h.turn x hx).1, (h.turn x hx).2, Pi.neg_apply]; constructor <;> ring
  kill t ht := by
    obtain ⟨A, a, hn, hh⟩ := h.kill t ht
    exact ⟨A, a, hn, fun x hx => (hh x hx).symm⟩

/-- The differentials of the real and imaginary part of `c_l` are the real and imaginary part of `dc_l`. -/
theorem axes (ha : AnalyticOnNhd ℝ (c l) U) (hx : x ∈ U) (z : E3) :
    fderiv ℝ (fun y => (c l y).re) x z = (fderiv ℝ (c l) x z).re ∧
    fderiv ℝ (fun y => (c l y).im) x z = (fderiv ℝ (c l) x z).im := by
  have hd := (ha x hx).differentiableAt.hasFDerivAt
  exact ⟨DFunLike.congr_fun (Complex.reCLM.hasFDerivAt.comp x hd).fderiv z,
    DFunLike.congr_fun (Complex.imCLM.hasFDerivAt.comp x hd).fderiv z⟩

/-- On a quasisymmetric regular leaf a nonzero frame field annihilates `F`
and every `c_l`. -/
theorem killed (d : ClosedData U Γ B p s I T c) (hu : V ⊆ U) (hF : FrameHyp V B m)
    {t : ℝ} (hc : IsCompact (leaf V m t)) (hn : IsConnected (leaf V m t))
    (hq : IsQuasisymmetricOn (leaf V m t) B m) :
    ∃ w : ℝ × ℝ, w ≠ 0 ∧ (∀ x ∈ leaf V m t, QS.Analytic.slope B m w x = 0) ∧
      ∀ l, ∀ x ∈ leaf V m t, fderiv ℝ (c l) x (frameField B m w.1 w.2 x) = 0 := by
  have ⟨X, _, _, _, hX, _⟩ := hq
  obtain ⟨w, hw, hs⟩ := (quasisymmetricOn_iff_slope hF hX).mp hq
  exact ⟨w, hw, hs, d.kill _ _ _ hu hF hc hn (current_tangent hF hX) w hs⟩

/-- The real and imaginary part of `c_l` are a pair with rate `πl/T`. -/
theorem mode_pair (d : ClosedData U Γ B p s I T c) (l : ℤ) :
    Pair U Γ B s I (fun y => (c l y).re) (fun y => (c l y).im)
      (fun y => Real.pi * l / T y) where
  left x hx := (Complex.reCLM.analyticAt _).comp (d.coeff l x hx)
  right x hx := (Complex.imCLM.analyticAt _).comp (d.coeff l x hx)
  rate := by
    refine ⟨fun x hx => analyticAt_const.div (d.period.1 x hx) (d.pos x hx).ne', ?_⟩
    intro t ht x hx y hy
    dsimp only
    rw [d.period.2 t ht x hx y hy]
  radius := by
    convert d.weight l using 1
    funext x
    rw [rad, Complex.sq_norm, Complex.normSq_apply, sq, sq]
  turn x hx := by
    rw [(axes (d.coeff l) hx _).1, (axes (d.coeff l) hx _).2, d.along l x hx]
    simp only [Complex.smul_re, Complex.smul_im, Complex.I_mul_re, Complex.I_mul_im, smul_eq_mul]
    constructor <;> ring
  kill t ht := by
    obtain ⟨w, hw, hz, hk⟩ := killed d sdiff_subset (frameHyp d.eq)
      (d.eq.label.compact _ (d.band.1 ht)) (d.eq.label.connected _ (d.band.1 ht)) (d.qs t ht)
    refine ⟨w.1, w.2, ?_, fun x hx => ?_⟩
    · intro he
      obtain ⟨y, hy, hv⟩ := d.varying t ht
      have hw1 : w.1 ≠ 0 := fun h => hw (Prod.ext h he)
      apply (mul_ne_zero hw1 hv)
      have hs : frameField B s w.1 w.2 y = w.1 • frameField B s 1 0 y := by
        simp only [frameField, he, zero_smul, one_smul, add_zero]
        exact smul_comm _ _ _
      simpa only [QS.Analytic.slope, hs, map_smul, smul_eq_mul] using hz y hy
    · rw [(axes (d.coeff l) hx.1.1 _).1, (axes (d.coeff l) hx.1.1 _).2, hk _ _ hx]
      simp

variable (q : Pair U Γ B s I u v b)
include q

/-- `(∇u × ∇v) × B = -bF ∇w`. -/
theorem Pair.cross_field (hx : x ∈ U) :
    cross (cross (gradient u x) (gradient v x)) (B x) =
      -(b x * ‖B x‖ ^ 2) • gradient (rad u v) x := by
  rw [cross_cross_eq_left, ← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient,
    (q.turn x hx).1, (q.turn x hx).2,
    grad_rad (q.left x hx).differentiableAt (q.right x hx).differentiableAt]
  module

/-- Step C5.1. `∇u × ∇v = j B + b ∇w × B`. -/
theorem Pair.decompose (hx : x ∈ U) (hn : B x ≠ 0) :
    cross (gradient u x) (gradient v x) =
      jac B u v x • B x + b x • cross (gradient (rad u v) x) (B x) := by
  have hn' := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have he := cross_cross_eq (B x) (cross (gradient u x) (gradient v x)) (B x)
  rw [q.cross_field hx, cross_smul_right, cross_swap (B x), real_inner_self_eq_norm_sq,
    real_inner_comm _ (B x)] at he
  apply smul_right_injective _ hn'
  dsimp only
  rw [smul_add, smul_smul, jac, mul_div_cancel₀ _ hn']
  rw [← eq_sub_iff_add_eq.mp he]
  module

/-- Step C5.2. The Jacobian `j` is an invariant. -/
theorem Pair.jac_inv (d : ClosedData U Γ B p s I T c) : Inv U Γ s I (jac B u v) := by
  constructor
  · intro y hy
    have hc := contDiffAt_cross (n := ω) (contDiffAt_gradient (q.left y hy).contDiffAt)
      (contDiffAt_gradient (q.right y hy).contDiffAt)
    have hB := (d.an y hy).contDiffAt (n := ω)
    exact ((hc.inner ℝ hB).div (hB.norm_sq ℝ)
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (d.eq.nonzero y hy)))).analyticAt
  obtain ⟨a, -, h⟩ := profile d q.radius
  intro t ht
  obtain ⟨A, k, hk, hk'⟩ := q.kill t ht
  have formula (y) (hy : y ∈ leaf (U \ Γ) s t) :
      jac B u v y * k = b y * deriv a t * A := by
    have he := cross_cross_eq_left (gradient u y) (gradient v y) (frameField B s A k y)
    rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, (hk' y hy).1, (hk' y hy).2,
      zero_smul, zero_smul, sub_zero, q.decompose hy.1.1 (d.eq.nonzero y hy.1.1),
      cross_add_left, cross_smul_left, cross_smul_left,
      cross_frameField (d.eq.nonzero y hy.1.1) (d.eq.label.tangent _ hy.1),
      (h _ hy.1 (hy.2.symm ▸ ht)).2, hy.2, cross_smul_left, cross_smul_left, cross_cross_eq_left,
      inner_gradient_frameField (d.eq.label.tangent _ hy.1), inner_frameField (d.eq.nonzero y hy.1.1),
      zero_smul, zero_sub, smul_neg, smul_neg, ← sub_eq_add_neg, sub_eq_zero,
      smul_smul, smul_smul, smul_smul] at he

    exact smul_left_injective ℝ (d.eq.label.regular y hy.1) he
  intro x hx y hy
  exact mul_right_cancel₀ hk (by rw [formula x hx, formula y hy, q.rate.2 t ht x hx y hy])

end QS.Inner
