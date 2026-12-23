module

public import QS.Proofs.ZeroJoinMeridianStrain
public import QS.Proofs.ZeroJoinMeridianErrors
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Negligible scalar sources for the frame equations and their transformed versions and bounds
for the frame unknowns. The order calculus is closed under smooth coefficients and arbitrary
fixed directional derivatives on the same slabs. -/

@[expose] public section

namespace QS.Meridian

open Set Filter Topology
open scoped ContDiff

/-- Smooth on the common open collar and of the indicated order up to losses.
Use `Controlled.jets` to read off the estimates at any fixed derivative order. -/
structure Controlled (U : Set E3) (D : ℝ → Set E3) (F : ℝ → ℝ) (a : ℝ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E3 → E) : Prop where
  smooth : ContDiffOn ℝ ∞ g U
  bound : Order D F a g

variable {S C U : Set E3} {D : ℝ → Set E3} {F : ℝ → ℝ} {a : ℝ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g k : E3 → E}

namespace Controlled

theorem of_jets (hg : ContDiffOn ℝ ∞ g U)
    (hj : ∀ j : ℕ, Order D F a (iteratedFDeriv ℝ j g)) : Controlled U D F a g :=
  ⟨hg, by simpa only [Order, Bound, JoinInterpolation.Single.Bound,
    norm_iteratedFDeriv_zero] using hj 0⟩

theorem jets (hg : Controlled U D F a g) (hs : Slabs S C U D) (hf : Rapid F) (j : ℕ) :
    Order D F a (iteratedFDeriv ℝ j g) := hs.jets hf j hg.smooth hg.bound

theorem derivative (hg : Controlled U D F a g) (hs : Slabs S C U D) (hf : Rapid F) :
    Controlled U D F a (fderiv ℝ g) :=
  ⟨hg.smooth.fderiv_of_isOpen hs.isOpen (by simp), hs.fderiv_order hf hg.smooth hg.bound⟩

theorem add (hg : Controlled U D F a g) (hk : Controlled U D F a k) :
    Controlled U D F a (fun x => g x + k x) :=
  ⟨hg.smooth.add hk.smooth, fun b hb hba => (hg.bound b hb hba).sum_bound
    (hk.bound b hb hba) fun _ _ _ => norm_add_le _ _⟩

theorem sub (hg : Controlled U D F a g) (hk : Controlled U D F a k) :
    Controlled U D F a (fun x => g x - k x) :=
  ⟨hg.smooth.sub hk.smooth, fun b hb hba => (hg.bound b hb hba).sum_bound
    (hk.bound b hb hba) fun _ _ _ => norm_sub_le _ _⟩

theorem neg (hg : Controlled U D F a g) : Controlled U D F a (fun x => -g x) :=
  ⟨hg.smooth.neg, fun b hb hba =>
    (hg.bound b hb hba).compare zero_le_one fun _ _ _ => by rw [norm_neg, one_mul]⟩

theorem dominated {E' E'' : Type} [NormedAddCommGroup E'] [NormedAddCommGroup E'']
    [NormedSpace ℝ E''] {k : E3 → E'} {l : E3 → E''} (hg : Controlled U D F a g)
    (hs : Slabs S C U D) (hk : ContinuousOn k U) (hl : ContDiffOn ℝ ∞ l U)
    (hle : ∀ x, ‖l x‖ ≤ ‖g x‖ * ‖k x‖) : Controlled U D F a l := by
  obtain ⟨M, hM⟩ := hs.compact.exists_bound_of_continuousOn (hk.mono hs.inside)
  refine ⟨hl, fun b hb hba => (hg.bound b hb hba).compare (le_max_right M 0) fun ε x hx => ?_⟩
  rw [mul_comm]
  exact (hle x).trans (mul_le_mul_of_nonneg_left
    ((hM _ (hs.subset ε hx)).trans (le_max_left _ _)) (norm_nonneg _))

theorem apply_vector {L : E3 → E3 →L[ℝ] E} (hL : Controlled U D F a L) (hs : Slabs S C U D)
    {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W U) :
    Controlled U D F a (fun x => L x (W x)) :=
  hL.dominated hs hW.continuousOn (hL.smooth.clm_apply hW) fun _ => (L _).le_opNorm _

theorem inner_right {v : E3 → E3} (hv : Controlled U D F a v) (hs : Slabs S C U D)
    {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W U) :
    Controlled U D F a (fun x => inner ℝ (v x) (W x)) :=
  hv.dominated hs hW.continuousOn (hv.smooth.inner ℝ hW) fun _ => norm_inner_le_norm _ _

variable {p q : E3 → ℝ}

theorem mul_left (hp : Controlled U D F a p) (hs : Slabs S C U D)
    (hq : ContDiffOn ℝ ∞ q U) : Controlled U D F a (fun x => q x * p x) :=
  hp.dominated hs hq.continuousOn (hq.mul hp.smooth) fun _ => by rw [norm_mul, mul_comm]

theorem div (hp : Controlled U D F a p) (hs : Slabs S C U D)
    (hq : ContDiffOn ℝ ∞ q U) (hne : ∀ x ∈ U, q x ≠ 0) :
    Controlled U D F a (fun x => p x / q x) :=
  hp.dominated hs (hq.inv hne).continuousOn (hp.smooth.div hq hne) fun _ => by
    rw [div_eq_mul_inv, norm_mul, Pi.inv_apply]

theorem directional (hp : Controlled U D F a p) (hs : Slabs S C U D) (hf : Rapid F)
    {W : E3 → E3} (hW : ContDiffOn ℝ ∞ W U) : Controlled U D F a (along W p) :=
  (hp.derivative hs hf).apply_vector hs hW

end Controlled

/-- The five frame equations and their transformed versions use just these six errors. -/
structure Forcing (f : Meridian) (U : Set E3) (D : ℝ → Set E3) (F : ℝ → ℝ)
    (v : E3 → E3) (H : E3 → ℝ) : Prop where
  Ta : Controlled U D F 2 (f.errT v H)
  Tu : Controlled U D F 2 (f.errU v H)
  Xd : Controlled U D F 2 (f.errD v H)
  Xa : Controlled U D F 2 (f.errX v H)
  Py : Controlled U D F 2 (f.errY v H)
  PH : Controlled U D F 2 (f.errH H)

variable {f : Meridian} {v B : E3 → E3} {Ψ H : E3 → ℝ}

theorem Estimates.forcing (he : Estimates f D F v B Ψ H) (h : f.Regular U)
    (hs : Slabs S C U D) (hv : ContDiffOn ℝ ∞ v U) (hH : ContDiffOn ℝ ∞ H U) :
    Forcing f U D F v H := by
  have hL := Controlled.of_jets (h.smooth_strain hv hH) he.strain
  have hr := hL.apply_vector hs f.smooth_R.contDiffOn
  have ht : Controlled U D F 2 (f.errT v H) :=
    ((hL.apply_vector hs h.smooth_T).sub (hr.mul_left hs h.smooth_omega)).div hs
      (contDiffOn_const.mul h.smooth_b) (fun x hx => mul_ne_zero two_ne_zero (h.b_pos hx).ne')
  have hu : Controlled U D F 2 (f.errU v H) :=
    hr.div hs (h.smooth_b.mul (h.smooth_rho.pow 2))
      (fun x hx => mul_ne_zero (h.b_pos hx).ne' (pow_ne_zero _ (h.rho_pos hx).ne'))
  have htr := Controlled.of_jets (h.smooth_transport hH) he.transport
  exact ⟨ht, hu, (ht.mul_left hs h.smooth_ell).neg,
    ((hL.apply_vector hs h.smooth_N).mul_left hs h.smooth_ell).div hs h.smooth_b
      (fun _ hx => (h.b_pos hx).ne'),
    ht.add (hu.mul_left hs h.smooth_L), htr.div hs h.smooth_b (fun _ hx => (h.b_pos hx).ne')⟩

/-- The fixed-mode variables, including the **unmultiplied** transverse derivative Xu. -/
structure Variables (f : Meridian) (U : Set E3) (D : ℝ → Set E3) (F : ℝ → ℝ)
    (v : E3 → E3) (H : E3 → ℝ) : Prop where
  a : Controlled U D F 1 (f.a v)
  d : Controlled U D F 1 (f.d v)
  u : Controlled U D F 1 (f.u v)
  y : Controlled U D F 1 (f.y v)
  defect : Controlled U D F 1 H
  e : Controlled U D F 1 (along f.P (f.d v))
  s₀ : Controlled U D F 1 (along f.X (f.u v))
  weighted : Controlled U D F 1 (fun x => f.A x * along f.X (f.u v) x)

theorem Estimates.variables (he : Estimates f D F v B Ψ H) (h : f.Regular U)
    (hs : Slabs S C U D) (hv : ContDiffOn ℝ ∞ v U) (hH : ContDiffOn ℝ ∞ H U) :
    Variables f U D F v H := by
  have hv' := Controlled.of_jets hv he.departure
  have ha : Controlled U D F 1 (f.a v) := hv'.inner_right hs h.smooth_T
  have hd : Controlled U D F 1 (f.d v) := hv'.inner_right hs h.smooth_N
  have hu : Controlled U D F 1 (f.u v) :=
    (hv'.inner_right hs h.smooth_E).div hs h.smooth_rho (fun _ hx => (h.rho_pos hx).ne')
  have h₀ := hu.directional hs he.rapid h.smooth_X
  exact ⟨ha, hd, hu, ha.add (hu.mul_left hs h.smooth_L), Controlled.of_jets hH he.defect,
    hd.directional hs he.rapid h.smooth_P, h₀, h₀.mul_left hs h.smooth_A⟩

end QS.Meridian
