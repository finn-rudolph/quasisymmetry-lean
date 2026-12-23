module

public import QS.Proofs.ZeroJoinHighTrace
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp

/-! The tangent, curvature, speed and radius are analytic along the
magnetic lines. Compactness excludes a straight line and a vertical one. -/

public section

namespace QS.Meridian.High.Join

variable {A₀ : ℝ}

open Set Filter Topology
open scoped ContDiff

variable {b : Join A₀} {x : E3} {u v : E3 → ℝ}

variable (b)

theorem inv_A : Inv b.f b.U b.f.A := (invariants b.reg).A

theorem trace_k : b.Trace b.f.k :=
  ⟨⟨b.reg.smooth_k,fun _ hx => b.reg.inv_k hx⟩,fun p => p.k_an⟩
theorem trace_b : b.Trace b.f.b :=
  ⟨⟨b.reg.smooth_b,fun _ hx => b.reg.inv_b hx⟩,fun p => p.speed_an⟩
theorem trace_rho : b.Trace b.f.ρ :=
  ⟨⟨b.reg.smooth_rho,fun x _ => b.reg.inv_rho x⟩,fun p => p.rho_an⟩
theorem trace_z : b.Trace b.f.z :=
  ⟨⟨b.reg.smooth_z,fun _ hx => b.reg.inv_z hx⟩,fun p => p.z_an⟩
theorem trace_t : b.Trace b.f.t := by
  apply (b.trace_rho.T.mul (b.trace_rho.inv fun _ h => (b.reg.rho_pos h).ne')).congr
    ⟨b.reg.smooth_t,fun _ hx => b.reg.inv_t hx⟩
  intro x _
  exact (div_eq_mul_inv _ _).symm
theorem trace_g : b.Trace b.f.g := by
  apply (b.trace_b.T.mul (b.trace_b.inv fun _ h => (b.reg.b_pos h).ne')).congr
    ⟨b.reg.smooth_g,fun _ hx => b.reg.inv_g hx⟩
  intro x _
  exact (div_eq_mul_inv _ _).symm

/-- The pairing is the constant `α c` on the join. -/
theorem trace_A : b.Trace b.f.A :=
  (Trace.const (b := b) A₀).congr b.inv_A fun _ hx => (pair hx).symm

theorem trace_L : b.Trace b.f.L :=
  (b.trace_A.mul (b.trace_b.inv fun _ h => (b.reg.b_pos h).ne')).congr
    ⟨b.reg.smooth_L,fun _ hx => b.reg.inv_L hx⟩ fun _ _ => (div_eq_mul_inv _ _).symm

theorem trace_pitch : b.Trace b.f.pitch :=
  (b.trace_L.mul ((b.trace_rho.mul b.trace_rho).inv fun _ h =>
    mul_ne_zero (b.reg.rho_pos h).ne' (b.reg.rho_pos h).ne')).congr
    ⟨b.reg.smooth_omega,fun _ hx => b.reg.inv_pitch hx⟩ fun _ _ => by
      simp only [Pi.mul_apply, Pi.inv_apply, Meridian.pitch, div_eq_mul_inv, sq]

theorem trace_eta : b.Trace b.f.η := b.trace_L.mul b.trace_pitch

theorem trace_beta : b.Trace (terms b.f).β := b.trace_k.sub (b.trace_eta.mul b.trace_z)

variable {b}

/-- At a maximum on the join of a smooth function, its derivative along
`T` vanishes. A field line gives `b (T u + pitch R u) = 0`, the rotation gives `R u = 0`. -/
theorem max_point (hu : ContDiffOn ℝ ∞ u b.U) (hx : x ∈ b.S) (hm : IsMaxOn u b.S x) :
    along b.f.T u x = 0 := by
  obtain ⟨p,_,_,_,h₀,_⟩ := path hx hx
  have hR : along b.f.R u x = 0 := by
    have h : IsLocalMax (fun φ => u (rotatePoint b.o b.e φ x)) 0 :=
      Eventually.of_forall fun φ => by
        simp only [rotatePoint_zero]; exact hm (b.rotates x hx φ)
    exact h.hasDerivAt_eq_zero (rotation_deriv hu (b.inside hx))
  have h : IsLocalMax (u ∘ p.γ) 0 :=
    Eventually.of_forall fun t => by simp only [Function.comp_apply,h₀]; exact hm (p.stays t)
  have he := h.hasDerivAt_eq_zero (p.scalar_any hu 0)
  rw [h₀, hR, mul_zero, add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (b.reg.b_pos (b.inside hx)).ne'

variable (b)

theorem curved (hx : x ∈ b.S) : ¬ EqOn b.f.k 0 b.S := by
  intro h
  let u := fun y => inner ℝ y (b.f.T y)
  have hu : ContDiffOn ℝ ∞ u b.U := contDiffOn_id.inner ℝ b.reg.smooth_T
  obtain ⟨y,hy,hm⟩ := b.compact.exists_isMaxOn ⟨x,hx⟩ (hu.continuousOn.mono b.inside)
  have he := b.max_point hu hy hm
  have hk : b.f.k y = 0 := h hy
  unfold along u at he
  change fderiv ℝ (fun y => inner ℝ (id y) (b.f.T y)) y (b.f.T y) = 0 at he
  rw [fderiv_inner_apply ℝ (differentiableAt_id)
    (b.reg.diff b.reg.smooth_T (b.inside hy)),b.reg.dT_T (b.inside hy),hk,zero_smul] at he
  simp [b.reg.norm_T (b.inside hy)] at he

theorem turns (hx : x ∈ b.S) : ¬ EqOn b.f.t 0 b.S := by
  intro h
  let u := fun y => inner ℝ b.e y
  have hu : ContDiffOn ℝ ∞ u b.U := contDiffOn_const.inner ℝ contDiffOn_id
  obtain ⟨y,hy,hm⟩ := b.compact.exists_isMaxOn ⟨x,hx⟩ (hu.continuousOn.mono b.inside)
  have he := b.max_point hu hy hm
  have ht : b.f.t y = 0 := h hy
  have hc := b.reg.dR_T (b.inside hy)
  rw [R_deriv,ht,zero_smul] at hc
  change cross b.e (b.f.T y) = 0 at hc
  have hn := norm_cross_sq_eq b.e (b.f.T y)
  have ho : inner ℝ b.e (b.f.T y) = 0 := by
    unfold along u at he
    change fderiv ℝ (fun y => inner ℝ b.e (id y)) y (b.f.T y) = 0 at he
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) differentiableAt_id] at he
    simpa using he
  simp [hc,ho,b.setting.unit,b.reg.norm_T (b.inside hy)] at hn

variable (b : Join 0)

theorem varying (hl : HasAngularLeaves b.V b.B b.s b.I) :
    ∃ x ∈ b.S, ∃ y ∈ b.S, b.f.b x ≠ b.f.b y := by
  obtain ⟨X,M,N,v,hX,hc,_,⟨u,w,hne⟩,hv⟩ := hl _ b.setting.mem
  have hs (r : ℝ) : ∃ x ∈ b.S, b.f.b x = v r := by
    obtain ⟨z,hz⟩ : ∃ z : ℝ × ℝ, (M:ℝ)*z.1 - (N:ℝ)*z.2 = r := by
      by_cases hm : M = 0
      · have hn : N ≠ 0 := by intro he; simp [hm,he] at hc
        have hn' : (N:ℝ) ≠ 0 := by exact_mod_cast hn
        exact ⟨(0,-r/N),by simp [hm]; field_simp⟩
      · have hm' : (M:ℝ) ≠ 0 := by exact_mod_cast hm
        exact ⟨(r/M,0),by simp; field_simp⟩
    have hm : X z ∈ b.S := by rw [S,← hX.range_eq]; exact ⟨_,rfl⟩
    exact ⟨_,hm,by rw [← strength hm,hv,hz]⟩
  obtain ⟨x,hx,he⟩ := hs u
  obtain ⟨y,hy,hf⟩ := hs w
  exact ⟨x,hx,y,hy,by rwa [he,hf]⟩

end QS.Meridian.High.Join
