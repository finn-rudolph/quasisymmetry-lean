module

public import QS.Proofs.DefiniteDiskLocal
public import QS.Defs.OrbitDisk
public import QS.Proofs.DefiniteChartFlux
public import QS.Proofs.DefiniteChartDivision
import QS.Proofs.DefiniteDiskTopology
import QS.Proofs.DefiniteDiskScale
import QS.Proofs.PrimitiveRankProjection
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! The intermediate chart has a straightened Boozer field Y and the
radial differential of the primitive. These two identities imply the
physical contravariant field, including its volume normalization. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set BoozerDisk
open scoped ContDiff Topology

structure FieldChart (U Γ : Set E3) (B : E3 → E3) (p : E3 → ℝ) (Φ : ℝ → E3 → E3)
    (K : E3 → E3) (Ψ : E3 → ℝ) (d : BoozerDisk) (Q : ℝ → ℝ) : Prop where
  unit : d.g = 1
  pos : 0 < d.δ
  smooth : ContDiffOn ℝ ∞ d.X d.domain
  image : d.X '' d.domain ⊆ U
  fibers : ∀ y ∈ d.domain, ∀ y' ∈ d.domain,
    d.X y = d.X y' ↔ y.2 = y'.2 ∧ ∃ a : ℤ, y.1 - y'.1 = (a : ℝ) * d.period
  base : d.X (0,0) ∈ Γ
  action : ∀ z ∈ d.disk, ∀ l t : ℝ, d.X (l + d.g * t, z) = Φ t (d.X (l,z))
  smooth_Q : ContDiffOn ℝ ∞ Q d.fluxes
  smooth_G : ContDiffOn ℝ ∞ d.G d.fluxes
  smooth_speed : ContDiffOn ℝ ∞ d.omega d.fluxes
  smooth_pressure : ContDiffOn ℝ ∞ d.pPhys d.fluxes
  ne_Q : ∀ u ∈ d.fluxes, Q u ≠ 0
  ne_speed : ∀ u ∈ d.fluxes, d.omega u ≠ 0
  pressure : ∀ y ∈ d.domain, p (d.X y) = d.pPhys (ψ y.2)
  pairing : ∀ y ∈ d.domain, angularPairing B K (d.X y) = d.G (ψ y.2)
  field : ∀ y ∈ d.domain, boozerField B (d.X y) = Q (ψ y.2) • d.W y
  primitive : ∀ y ∈ d.domain, y.2 ≠ 0 →
    fderiv ℝ (Ψ ∘ d.X) y (0,y.2) = d.omega (ψ y.2) * q y.2

theorem W_eq (d : BoozerDisk) (y : ℝ × ℝ × ℝ) :
    d.W y = fderiv ℝ d.X y (1, d.omega (ψ y.2) • R y.2) := by
  rw [fderiv_X_apply]
  simp only [W, R, one_smul, Prod.smul_mk, smul_eq_mul, smul_sub, smul_smul,
    mul_neg, neg_smul]
  abel

private theorem inner_radial (a b k : E3) (r om u v : ℝ) :
    inner ℝ (cross (r • (k + om • (u • b - v • a))) k) (u • a + v • b) =
      om * (u ^ 2 + v ^ 2) * (r * inner ℝ a (cross b k)) := by
  have h1 : inner ℝ (cross b k) a = inner ℝ a (cross b k) := real_inner_comm _ _
  have h2 : inner ℝ (cross a k) b = -inner ℝ a (cross b k) := by
    rw [inner_cross_eq, cross_swap k b, inner_neg_right]
  rw [cross_smul_left, cross_add_left, cross_self_eq_zero, zero_add, cross_smul_left,
    cross_sub_left, cross_smul_left, cross_smul_left]
  simp only [real_inner_smul_left, inner_sub_left, inner_add_right, real_inner_smul_right,
    inner_cross_self_left, h1, h2]
  ring

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ} {d : BoozerDisk} {Q : ℝ → ℝ}

theorem FieldChart.generator (h : FieldChart U Γ B p Φ K Ψ d Q) (hact : IsFreeCircleAction U Φ K)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) : d.Xl y = K (d.X y) := by
  have e := generator_of h.smooth hact h.image h.action hy
  rwa [h.unit, one_smul] at e

theorem q_pos {z : ℝ × ℝ} (hz : z ≠ 0) : 0 < q z := by
  have h : z.1 ≠ 0 ∨ z.2 ≠ 0 := by
    by_contra! h
    exact hz (Prod.ext h.1 h.2)
  unfold q
  rcases h with h | h <;> positivity

theorem FieldChart.volume_off (h : FieldChart U Γ B p Φ K Ψ d Q)
    (hF : IsAngularFilling U Γ B p s I)
    (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ d.domain) (hz : y.2 ≠ 0) :
    strengthSq B (d.X y) * Q (ψ y.2) * d.S y = 1 := by
  have hx : d.X y ∈ U := h.image ⟨y,hy,rfl⟩
  have hp := h.primitive y hy hz
  have hd := (h.smooth.contDiffAt ((isOpen_domain d).mem_nhds hy)).differentiableAt (by simp)
  have hd' := (hC.extended.primitive.smooth.contDiffAt
    (hF.equilibrium.isOpen.mem_nhds hx)).differentiableAt (by simp)
  rw [fderiv_comp _ hd' hd, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient,
    hC.extended.primitive.gradient_eq _ hx, ← h.generator hC.extended.action hy,
    PrimitiveRank.field_eq_smul_boozer hF hx, h.field y hy, smul_smul, fderiv_X_apply] at hp
  simp only [zero_smul, zero_add, W, inner_radial] at hp
  apply mul_left_cancel₀ (mul_ne_zero (h.ne_speed _ (mem_flux hy.2)) (q_pos hz).ne')
  rw [mul_one]
  exact hp

end QS.DefiniteDisk.Chart
