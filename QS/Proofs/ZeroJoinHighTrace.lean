module

public import QS.Proofs.ZeroJoinHighPath
public import QS.Statements.MagneticTimeAnalytic
import QS.Proofs.MagneticTimeAnalytic
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.FieldSimp

/-! Magnetic-time analyticity and propagation of a zero of infinite
tangential order on the joining torus. -/

@[expose] public section

namespace QS.Meridian.High.Join

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff
noncomputable section

variable {b : Join A₀} {x : E3} {u v : E3 → ℝ}

/-- The derivative along the rotation of a smooth function at a point of `U`. -/
theorem rotation_deriv (hu : ContDiffOn ℝ ∞ u b.U) (hx : x ∈ b.U) :
    HasDerivAt (fun φ => u (rotatePoint b.o b.e φ x)) (along b.f.R u x) 0 := by
  have ht := hasDerivAt_rotatePoint (o := b.o) b.setting.unit x 0
  rw [rotatePoint_zero] at ht
  have hd : HasFDerivAt u (fderiv ℝ u x) (rotatePoint b.o b.e 0 x) := by
    rw [rotatePoint_zero]; exact (b.reg.diff hu hx).hasFDerivAt
  exact hd.comp_hasDerivAt (0:ℝ) ht

namespace Path

variable (p : b.Path)

theorem onU (t) : p.γ t ∈ b.U := b.inside (p.stays t)
theorem pos (t) : 0 < b.f.b (p.γ t) := b.reg.b_pos (p.onU t)

theorem velocity' (t) : HasDerivAt p.γ (b.f.star (p.γ t)) t := by
  rw [← field (p.stays t)]; exact p.velocity t

theorem curve (t) : AnalyticAt ℝ p.γ t := by
  have h : IsMagneticTrajectory b.V b.B univ p.γ :=
    ⟨isOpen_univ,ordConnected_univ,univ_nonempty,fun {t} _ => (p.stays t).1,
      fun t _ => (p.velocity t).hasDerivWithinAt⟩
  have he := b.setting.band.equilibrium
  have hm : IsScalarMHD b.V b.B b.p :=
    ⟨he.isOpen,he.field_smooth,he.pressure_smooth,he.solenoidal,he.balance⟩
  exact (MagneticTimeAnalytic.proof _ _ _ hm).1 _ _ h t trivial

/-- The derivative of a smooth function along a path. -/
theorem scalar_any (hu : ContDiffOn ℝ ∞ u b.U) (t) :
    HasDerivAt (u ∘ p.γ) (b.f.b (p.γ t) *
      (along b.f.T u (p.γ t) + b.f.pitch (p.γ t) * along b.f.R u (p.γ t))) t := by
  have h := (b.reg.diff hu (p.onU t)).hasFDerivAt.comp_hasDerivAt t (p.velocity' t)
  rwa [Meridian.star, map_smul, smul_eq_mul, ← along, along_P] at h

/-- The derivative of an invariant function along a path. -/
theorem scalar (hu : Inv b.f b.U u) (t) :
    HasDerivAt (u ∘ p.γ) (b.f.b (p.γ t) * along b.f.T u (p.γ t)) t := by
  have h := p.scalar_any hu.smooth t
  rwa [R_invariant b.reg.unit (b.reg.diff hu.smooth (p.onU t)) (hu.eq _ (p.onU t)),
    mul_zero, add_zero] at h

theorem slope (hu : Inv b.f b.U u) :
    deriv (u ∘ p.γ) = (b.f.b ∘ p.γ) * (along b.f.T u ∘ p.γ) :=
  funext fun t => (p.scalar hu t).deriv

theorem cross_an {u v : ℝ → E3} {t} (hu : AnalyticAt ℝ u t) (hv : AnalyticAt ℝ v t) :
    AnalyticAt ℝ (fun s => cross (u s) (v s)) t := by
  apply ContDiffAt.analyticAt
  rw [← contDiffWithinAt_univ]
  obtain ⟨U,hU,h⟩ := (hu.contDiffAt (n := ω)).contDiffOn le_rfl (fun _ => rfl)
  obtain ⟨V,hV,h'⟩ := (hv.contDiffAt (n := ω)).contDiffOn le_rfl (fun _ => rfl)
  exact ((contDiffOn_cross (h.mono inter_subset_left)
    (h'.mono inter_subset_right)).contDiffAt (inter_mem hU hV)).contDiffWithinAt

theorem R_an (t) : AnalyticAt ℝ (b.f.R ∘ p.γ) t :=
  cross_an analyticAt_const ((p.curve t).sub analyticAt_const)

theorem rho_an (t) : AnalyticAt ℝ (b.f.ρ ∘ p.γ) t :=
  ((p.R_an t).contDiffAt.norm ℝ (b.reg.axis _ (p.onU t))).analyticAt

/-- The toroidal part of the velocity, `(α c / ρ²) R`, is analytic along a path. -/
theorem tor_an (t) :
    AnalyticAt ℝ (fun s => (A₀ / b.f.ρ (p.γ s) ^ 2) • b.f.R (p.γ s)) t :=
  (analyticAt_const.div ((p.rho_an t).pow 2)
    (pow_ne_zero _ (b.reg.rho_pos (p.onU t)).ne')).smul (p.R_an t)

theorem bT_eq (s) : b.f.b (p.γ s) • b.f.T (p.γ s) =
    deriv p.γ s - (A₀ / b.f.ρ (p.γ s) ^ 2) • b.f.R (p.γ s) := by
  rw [(p.velocity' s).deriv, star_eq (p.onU s), pair (p.stays s)]
  abel

/-- The poloidal speed is analytic along a path. -/
theorem speed_an (t) : AnalyticAt ℝ (b.f.b ∘ p.γ) t := by
  have h : b.f.b ∘ p.γ = fun r =>
      ‖deriv p.γ r - (A₀ / b.f.ρ (p.γ r) ^ 2) • b.f.R (p.γ r)‖ := by
    funext r
    rw [← p.bT_eq, norm_smul, b.reg.norm_T (p.onU r), mul_one, Real.norm_eq_abs,
      abs_of_pos (p.pos r)]
    rfl
  rw [h]
  apply ContDiffAt.analyticAt
  refine ((p.curve t).deriv.sub (p.tor_an t)).contDiffAt.norm ℝ ?_
  rw [Pi.sub_apply, ← p.bT_eq]
  exact smul_ne_zero (p.pos t).ne' (norm_ne_zero_iff.mp (by rw [b.reg.norm_T (p.onU t)]; simp))

theorem along_an (hu : Inv b.f b.U u)
    (ha : ∀ t, AnalyticAt ℝ (u ∘ p.γ) t) (t) :
    AnalyticAt ℝ (along b.f.T u ∘ p.γ) t := by
  have h : along b.f.T u ∘ p.γ = deriv (u ∘ p.γ) / (b.f.b ∘ p.γ) := by
    rw [p.slope hu]
    funext r
    simp only [Pi.div_apply,Pi.mul_apply,Function.comp_apply]
    exact (mul_div_cancel_left₀ _ (p.pos r).ne').symm
  rw [h]
  exact (ha t).deriv.div (p.speed_an t) (p.pos t).ne'

/-- The unit poloidal tangent is analytic along a path. -/
theorem T_an (t) : AnalyticAt ℝ (b.f.T ∘ p.γ) t := by
  have he : b.f.T ∘ p.γ = fun s => (b.f.b (p.γ s))⁻¹ •
      (deriv p.γ s - (A₀ / b.f.ρ (p.γ s) ^ 2) • b.f.R (p.γ s)) := by
    funext s
    rw [← p.bT_eq, inv_smul_smul₀ (p.pos s).ne']
    rfl
  rw [he]
  exact ((p.speed_an t).inv (p.pos t).ne').smul ((p.curve t).deriv.sub (p.tor_an t))

theorem N_an (t) : AnalyticAt ℝ (b.f.N ∘ p.γ) t := by
  rw [show b.f.N ∘ p.γ = fun s => cross (b.f.T (p.γ s)) (b.f.E (p.γ s))
    from funext fun s => (b.reg.cross_TE (p.onU s)).symm]
  exact cross_an (p.T_an t)
    (((p.rho_an t).inv (b.reg.rho_pos (p.onU t)).ne').smul (p.R_an t))

/-- The derivative of the tangent along the reference field. -/
theorem dT_star (hx : x ∈ b.U) :
    inner ℝ (fderiv ℝ b.f.T x (b.f.star x)) (b.f.N x) = b.f.b x * b.f.k x := by
  rw [Meridian.star, Meridian.P, map_smul, map_add, map_smul, b.reg.dT_T hx, b.reg.dT_R hx,
    inner_smul_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left,
    real_inner_self_eq_norm_sq, b.reg.norm_N hx, real_inner_comm, b.reg.NR hx]
  simp

/-- The curvature is analytic along a path. -/
theorem k_an (t) : AnalyticAt ℝ (b.f.k ∘ p.γ) t := by
  have he : b.f.k ∘ p.γ = fun s => inner ℝ ((b.f.b (p.γ s))⁻¹ •
      deriv (b.f.T ∘ p.γ) s) (b.f.N (p.γ s)) := by
    funext s
    have h := (b.reg.diff b.reg.smooth_T (p.onU s)).hasFDerivAt.comp_hasDerivAt s (p.velocity' s)
    rw [h.deriv, inner_smul_left, dT_star (p.onU s)]
    simp only [Function.comp_apply, RCLike.conj_to_real]
    field_simp [(p.pos s).ne']
  rw [he]
  exact ((((p.speed_an t).inv (p.pos t).ne').smul
    (p.T_an t).deriv).contDiffAt.inner ℝ (p.N_an t).contDiffAt).analyticAt

/-- The normal slope of the radius in terms of the frame. -/
theorem z_eq (hx : x ∈ b.U) :
    b.f.z x = inner ℝ (cross b.f.e (b.f.N x)) (b.f.R x) / b.f.ρ x ^ 2 := by
  have h := b.reg.dR_N hx
  rw [R_deriv] at h
  rw [h, inner_smul_left, real_inner_self_eq_norm_sq]
  have hρ := (b.reg.rho_pos hx).ne'
  simp only [RCLike.conj_to_real]
  change _ = _ * ‖b.f.R x‖ ^ 2 / b.f.ρ x ^ 2
  rw [show ‖b.f.R x‖ = b.f.ρ x from rfl]
  field_simp

theorem z_an (t) : AnalyticAt ℝ (b.f.z ∘ p.γ) t := by
  have he : b.f.z ∘ p.γ = fun s =>
      inner ℝ (cross b.f.e (b.f.N (p.γ s))) (b.f.R (p.γ s)) / b.f.ρ (p.γ s) ^ 2 :=
    funext fun s => z_eq (p.onU s)
  rw [he]
  exact (((cross_an analyticAt_const (p.N_an t)).contDiffAt.inner ℝ
    (p.R_an t).contDiffAt).analyticAt).div ((p.rho_an t).pow 2)
    (pow_ne_zero _ (b.reg.rho_pos (p.onU t)).ne')

end Path

/-- The poloidal derivative only depends on the restriction to S. The two
functions agree along a magnetic path and along the rotation orbit. Subtract
the common toroidal contribution, even when the pairing is nonzero. -/
theorem eq_tangent (hu : ContDiffOn ℝ ∞ u b.U) (hv : ContDiffOn ℝ ∞ v b.U)
    (he : EqOn u v b.S) : EqOn (along b.f.T u) (along b.f.T v) b.S := by
  intro x hx
  obtain ⟨p,_,_,_,h₀,_⟩ := path hx hx
  rw [← h₀]
  have h : u ∘ p.γ = v ∘ p.γ := funext fun t => he (p.stays t)
  have hr : (fun φ => u (rotatePoint b.o b.e φ (p.γ 0))) =
      fun φ => v (rotatePoint b.o b.e φ (p.γ 0)) :=
    funext fun φ => he (b.rotates _ (p.stays 0) φ)
  have hd := p.scalar_any hu 0
  have hdR := rotation_deriv (b := b) hu (p.onU 0)
  rw [h] at hd
  rw [hr] at hdR
  have eq := mul_left_cancel₀ (p.pos 0).ne' (hd.unique (p.scalar_any hv 0))
  rw [hdR.unique (rotation_deriv (b := b) hv (p.onU 0))] at eq
  exact add_right_cancel eq

/-- A function constant on the join has no tangential derivative there. -/
theorem tangent_const (hu : ContDiffOn ℝ ∞ u b.U) {r : ℝ} (he : ∀ x ∈ b.S, u x = r) :
    ∀ x ∈ b.S, along b.f.T u x = 0 := by
  intro x hx
  rw [eq_tangent (b := b) hu (v := fun _ => r) contDiffOn_const (fun y hy => he y hy) hx]
  simp [along]

structure Trace (b : Join A₀) (u : E3 → ℝ) : Prop extends Inv b.f b.U u where
  an : ∀ (p : b.Path) t, AnalyticAt ℝ (u ∘ p.γ) t

namespace Trace

theorem add (hu : b.Trace u) (hv : b.Trace v) : b.Trace (u+v) :=
  ⟨hu.toInv.add hv.toInv,fun p t => (hu.an p t).add (hv.an p t)⟩
theorem sub (hu : b.Trace u) (hv : b.Trace v) : b.Trace (u-v) :=
  ⟨hu.toInv.sub hv.toInv,fun p t => (hu.an p t).sub (hv.an p t)⟩
theorem mul (hu : b.Trace u) (hv : b.Trace v) : b.Trace (u*v) :=
  ⟨hu.toInv.mul hv.toInv,fun p t => (hu.an p t).mul (hv.an p t)⟩
theorem neg (hu : b.Trace u) : b.Trace (-u) :=
  ⟨hu.toInv.neg,fun p t => (hu.an p t).neg⟩
theorem const (c : ℝ) : b.Trace (fun _ => c) :=
  ⟨⟨contDiffOn_const,fun _ _ _ => rfl⟩,fun _ _ => analyticAt_const⟩
theorem inv (hu : b.Trace u) (hz : ∀ x ∈ b.U, u x ≠ 0) : b.Trace u⁻¹ :=
  ⟨hu.toInv.inv hz, fun p t => (hu.an p t).inv (hz _ (p.onU t))⟩

theorem T (hu : b.Trace u) : b.Trace (along b.f.T u) :=
  ⟨hu.toInv.along_T b.reg, fun p => p.along_an hu.toInv (hu.an p)⟩

theorem congr (hu : b.Trace u) (hv : Inv b.f b.U v) (he : EqOn u v b.S) : b.Trace v := by
  refine ⟨hv, fun p t => ?_⟩
  rw [show v ∘ p.γ = u ∘ p.γ from funext fun r => (he (p.stays r)).symm]
  exact hu.an p t

theorem order (p : b.Path) (n : ℕ) (hu : b.Trace u)
    (hz : ∀ j : ℕ, (along b.f.T)^[j] u (p.γ 0) = 0) :
    (n : ℕ∞) ≤ analyticOrderAt (u ∘ p.γ) 0 := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    have h₀ : (u ∘ p.γ) 0 = 0 := hz 0
    have hd := (hu.an p 0).analyticOrderAt_deriv_add_one
    simp only [h₀,sub_zero,p.slope hu.toInv,
      analyticOrderAt_mul (p.speed_an 0) (hu.T.an p 0)] at hd
    rw [← hd,Nat.cast_succ]
    refine add_le_add_left ?_ _
    exact le_add_left (ih hu.T (fun j => by simpa only [Function.iterate_succ_apply] using hz (j+1)))

theorem propagate (hu : b.Trace u) (hx : x ∈ b.S)
    (hz : ∀ j : ℕ, (along b.f.T)^[j] u x = 0) : EqOn u 0 b.S := by
  intro y hy
  obtain ⟨p,t,w,_,h₀,h₁⟩ := path hx hy
  have h : u ∘ p.γ = 0 :=
    (AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero 0 (hu.an p)).mp
      (ENat.eq_top_iff_forall_ge.mpr (fun n => order p n hu (h₀.symm ▸ hz)))
  have he := congrFun h t
  rw [Function.comp_apply,h₁] at he
  exact (hu.eq y (b.inside hy) w).symm.trans he

end Trace

theorem tangent_jet (f : Meridian) (j : ℕ) (u : E3 → ℝ) :
    jet f (List.replicate j false) u = (along f.T)^[j] u := by
  induction j generalizing u with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ,Function.iterate_succ_apply]
    exact ih _

theorem visible (hu : b.Trace u) (hx : x ∈ b.S) (hn : ¬ EqOn u 0 b.S) :
    Visible b.f x u := by
  by_contra hz
  apply hn
  apply hu.propagate hx
  intro j
  by_contra he
  exact hz ⟨List.replicate j false,by rwa [tangent_jet]⟩

/-! At zero pairing the toroidal term drops out of every scalar derivative. -/

variable {b : Join 0}

theorem Path.scalar_zero (p : b.Path) (hu : ContDiffOn ℝ ∞ u b.U) (t) :
    HasDerivAt (u ∘ p.γ) (b.f.b (p.γ t) * along b.f.T u (p.γ t)) t := by
  have h := p.scalar_any hu t
  rwa [pitch_eq, pair (p.stays t), zero_mul, zero_mul, add_zero] at h

end
end QS.Meridian.High.Join
