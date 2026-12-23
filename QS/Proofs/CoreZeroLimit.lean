module

public import QS.Proofs.CoreZeroBounds
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Passing from regular coefficients at the core to uniform estimates along an arbitrary sequence
of phases. -/

@[expose] public section

namespace QS.CoreZero.Background

open Filter Asymptotics Topology Set
open scoped ContDiff

variable {b : Background} {p : ℕ → E3} {W : Set E3} {x : E3}

theorem Critical.near {P : E3 → Prop} (h : b.Critical W p)
    (hp : ∀ x ∈ b.Γ, ∀ᶠ y in 𝓝 x, P y) : ∀ᶠ j in atTop, P (p j) := by
  have mem := h.close (interior {y | P y}) isOpen_interior fun x hx =>
    mem_interior_iff_mem_nhds.mpr (hp x hx)
  exact mem.mono fun _ hj => interior_subset hj

theorem Critical.bound_core {E : Type} [NormedAddCommGroup E] {f : E3 → E}
    (h : b.Critical W p) (hf : ∀ x ∈ b.Γ, ContinuousAt f x) :
    ∃ C : ℝ, ∀ᶠ j in atTop, ‖f (p j)‖ ≤ C := by
  obtain ⟨C, hC⟩ := (PrimitiveRank.isCompact_core b.fill).exists_bound_of_continuousOn
    (f := f) fun x hx => (hf x hx).continuousWithinAt
  refine ⟨C + 1, h.near (P := fun y => ‖f y‖ ≤ C + 1) ?_⟩
  intro x hx
  exact ((hf x hx).norm.eventually (gt_mem_nhds
    ((hC x hx).trans_lt (lt_add_one C)))).mono fun _ hy => le_of_lt hy

theorem Critical.regular {f : E3 → ℂ} (h : b.Critical W p)
    (hf : ∀ x ∈ b.Γ, ContinuousAt f x) : (f ∘ p) =O[atTop] (1 : Scalar) := by
  obtain ⟨C, hC⟩ := h.bound_core hf
  refine IsBigO.of_bound C ?_
  simpa only [Function.comp_apply, Pi.one_apply, norm_one, mul_one] using hC

theorem Critical.unit {f : E3 → ℂ} (h : b.Critical W p)
    (hf : ∀ x ∈ b.Γ, ContinuousAt f x) (hn : ∀ x ∈ b.Γ, f x ≠ 0) :
    (1 : Scalar) =O[atTop] (f ∘ p) := by
  have hb := h.regular (f := fun x => (f x)⁻¹) fun x hx => (hf x hx).inv₀ (hn x hx)
  have he := h.near (P := fun y => f y ≠ 0) fun x hx => (hf x hx).eventually_ne (hn x hx)
  obtain ⟨C, hC⟩ := hb.bound
  refine IsBigO.of_bound C ?_
  filter_upwards [he, hC] with j hj hjc
  simp only [Function.comp_apply, Pi.one_apply, norm_one, mul_one, norm_inv] at hjc ⊢
  exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hj)).mp hjc

theorem smooth_normal (hx : x ∈ b.Γ) : ContDiffAt ℝ ∞ (normal b.B) x := by
  have he := b.fill.equilibrium
  have hc := (ZeroMoment.contDiffOn_fieldCurvature he).contDiffAt
    (he.isOpen.mem_nhds (b.fill.axis.1 hx))
  have hn := b.core.curvature_pos x hx
  exact ((hc.norm ℝ (norm_pos_iff.mp hn)).inv hn.ne').smul hc

theorem smooth_binormal (hx : x ∈ b.Γ) : ContDiffAt ℝ ∞ (binormal b.B) x := by
  have he := b.fill.equilibrium
  have hcross : ContDiff ℝ ∞ (fun z : E3 × E3 => cross z.1 z.2) :=
    contDiffOn_univ.mp (contDiffOn_cross contDiffOn_fst contDiffOn_snd)
  have ht := (ZeroMoment.contDiffOn_fieldTangent he).contDiffAt
    (he.isOpen.mem_nhds (b.fill.axis.1 hx))
  exact hcross.contDiffAt.comp x (ht.prodMk (smooth_normal hx))

theorem smooth_shear (hx : x ∈ b.Γ) : ContDiffAt ℝ ∞ (shear b.B) x := by
  have he := b.fill.equilibrium
  have hd := (he.field_smooth.contDiffAt
    (he.isOpen.mem_nhds (b.fill.axis.1 hx))).fderiv_right (m := ∞) (by simp)
  have n := smooth_normal hx
  have l := smooth_binormal hx
  have f := (n.inner ℝ (hd.clm_apply n)).sub (l.inner ℝ (hd.clm_apply l))
  have g := (n.inner ℝ (hd.clm_apply l)).add (l.inner ℝ (hd.clm_apply n))
  exact ((Complex.ofRealCLM.contDiff.contDiffAt).comp x f).add
    (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt).comp x g))

end QS.CoreZero.Background
