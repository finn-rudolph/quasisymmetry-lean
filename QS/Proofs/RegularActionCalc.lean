module

public import QS.Proofs.RegularActionLeaf
public import Mathlib.LinearAlgebra.Determinant
import QS.Proofs.RegularActionAlgebra
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The conservation laws of `RegularAngularAction` (`statements/RegularAngularAction.md`), for the
action of `RegularActionLeaf` once it is known to be smooth.

* `field_act`: `DΦ_v(x) B(x) = B(Φ_v x)`. In the chosen chart `Φ_v ∘ X_t = X_t ∘ (· + v k)`, and
  `B = W(|B|², 0) = DX_t(u) w` for a constant `w`; `|B|` is invariant.
* `det_act`: `det DΦ_v(x) = 1`, by triple products of `∇s` and the two chart partials:
  `DX(1,0) × DX(0,1) = Δ/|B|² ∇s` with the constant row determinant `Δ`, and `∇s(Φ_v x)·DΦ_v
  ∇s(x)
  = |∇s(x)|²` since `s ∘ Φ_v = s`.
* `fderiv_gen_eq_zero`: an invariant function has zero derivative along `K` (`Ks = KF = 0`).
* `lieBracket_eq_zero`: `[K, B] = 0`, differentiating `DΦ_v B = B ∘ Φ_v` at `v = 0`, with the
  symmetry of the second derivative of `(v, x) ↦ Φ_v x`.
* `divergence_eq_zero`: `div K = 0` from `K = |B|⁻²(A(s) B + a(s) ∇s × B)`, `div B = 0`,
  `div (∇s × B) = -∇s · curl B`, and `∇s · curl B = 0`: by Binet–Cauchy
  `(curl B × B)·(∇s × B) = |B|² ∇s · curl B`, and the left side is `∇p · (∇s × B) = 0` because
  `p` is constant on the leaves (the pressure gradient may vanish). -/

@[expose] public section

namespace QS.RegularAction

open scoped ContDiff Topology
open Filter JointBoozer

/-! ### Slices of a two-variable map -/

theorem fderiv_slice_snd {F : ℝ → E3 → E3} {v : ℝ} {z : E3}
    (hd : DifferentiableAt ℝ (Function.uncurry F) (v, z)) (w : E3) :
    fderiv ℝ (F v) z w = fderiv ℝ (Function.uncurry F) (v, z) (0, w) := by
  have h1 : HasFDerivAt (fun z' : E3 => (v, z'))
      ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) z :=
    (hasFDerivAt_const v z).prodMk (hasFDerivAt_id z)
  have h2 := hd.hasFDerivAt.comp z h1
  have : F v = Function.uncurry F ∘ fun z' : E3 => (v, z') := rfl
  rw [this, h2.fderiv]
  simp

theorem hasDerivAt_slice_fst {F : ℝ → E3 → E3} {v : ℝ} {z : E3}
    (hd : DifferentiableAt ℝ (Function.uncurry F) (v, z)) :
    HasDerivAt (fun w => F w z) (fderiv ℝ (Function.uncurry F) (v, z) (1, 0)) v := by
  have h1 : HasDerivAt (fun w : ℝ => (w, z)) ((1 : ℝ), (0 : E3)) v :=
    HasDerivAt.prodMk (hasDerivAt_id v) (hasDerivAt_const v z)
  exact hd.hasFDerivAt.comp_hasDerivAt v h1

/-- The gradient of a function of the label. -/
theorem gradient_comp_label {ψ : ℝ → ℝ} {s : E3 → ℝ} {x : E3} {c : ℝ}
    (hψ : HasDerivAt ψ c (s x)) (hs : DifferentiableAt ℝ s x) :
    gradient (fun y => ψ (s y)) x = c • gradient s x := by
  have hc : HasFDerivAt (fun y => ψ (s y)) (c • fderiv ℝ s x) x :=
    hψ.comp_hasFDerivAt x hs.hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, hc.fderiv, real_inner_smul_left, ← fderiv_eq_inner_gradient]
  simp

/-- A function of the label has zero derivative along tangent vectors. -/
theorem fderiv_comp_label {A : ℝ → ℝ} {s : E3 → ℝ} {x w : E3} (hA : DifferentiableAt ℝ A (s x))
    (hs : DifferentiableAt ℝ s x) (hw : inner ℝ (gradient s x) w = 0) :
    fderiv ℝ (fun y => A (s y)) x w = 0 := by
  have : (fun y => A (s y)) = A ∘ s := rfl
  rw [this, fderiv_comp x hA hs, ContinuousLinearMap.comp_apply, fderiv_eq_inner_gradient s x w,
    hw, map_zero]

namespace Setting

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℝ → ℤ} {ε : ℝ → ℝ} {U : E3 → ℝ × ℝ}

section

variable (h : Setting V B p s I X M N ε U)
  (hsm : ContDiffOn ℝ ∞ (Function.uncurry (act V s X M N ε U)) (Set.univ ×ˢ V))
include h hsm

theorem act_contDiffAt {x : E3} (hx : x ∈ V) (v : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (act V s X M N ε U)) (v, x) :=
  hsm.contDiffAt ((isOpen_univ.prod h.frame.isOpen).mem_nhds ⟨trivial, hx⟩)

theorem act_differentiableAt {x : E3} (hx : x ∈ V) (v : ℝ) :
    DifferentiableAt ℝ (act V s X M N ε U v) x := by
  have h1 := (h.act_contDiffAt hsm hx v).comp x (contDiffAt_const.prodMk contDiffAt_id)
  exact h1.differentiableAt (by simp)

/-- `DΦ_v(DX_t(u) w) = DX_t(u + v k) w`. -/
theorem fderiv_act_chart {t : ℝ} (ht : t ∈ I) (u w : ℝ × ℝ) (v : ℝ) :
    fderiv ℝ (act V s X M N ε U v) (X t u) (fderiv ℝ (X t) u w) =
      fderiv ℝ (X t) (u + v • dir M N ε t) w := by
  have hd := h.act_differentiableAt hsm (h.chart_mem' ht u).1 v
  have hXd := chart_differentiable (h.chart ht)
  have hcomp : act V s X M N ε U v ∘ X t = fun u' => X t (u' + v • dir M N ε t) :=
    funext fun u' => h.act_chart ht u' v
  have e := fderiv_comp u hd (hXd u)
  rw [hcomp, fderiv_comp_add_right] at e
  have := congrArg (fun L => L w) e
  simpa using this.symm

/-- **`DΦ_v B = B ∘ Φ_v`.** -/
theorem field_act {x : E3} (hx : x ∈ V) (v : ℝ) :
    fderiv ℝ (act V s X M N ε U v) x (B x) = B (act V s X M N ε U v x) := by
  have ht := h.mem_I hx
  have hb := h.base x hx
  obtain ⟨w, hw1, hw2⟩ := exists_val h.frame (h.chart ht) (‖B x‖ ^ 2) 0
  have hBx : B x = fderiv ℝ (X (s x)) (U x) w := by
    rw [chart_fderiv_val h.frame (h.chart ht), hw1, hw2, hb]
    exact field_eq_frameField (h.frame.nonzero x hx)
  have key := h.fderiv_act_chart hsm ht (U x) w v
  rw [hb] at key
  have hyV := (h.act_mem hx v).1
  have hF : ‖B x‖ ^ 2 = ‖B (act V s X M N ε U v x)‖ ^ 2 := (h.strength_act hx v).symm
  have hy : X (s x) (U x + v • dir M N ε (s x)) = act V s X M N ε U v x :=
    (act_of_mem hx v).symm
  rw [hBx, key, chart_fderiv_val h.frame (h.chart ht), hw1, hw2, hy, hF]
  exact (field_eq_frameField (h.frame.nonzero _ hyV)).symm

/-- **Volume.** `det DΦ_v = 1`. -/
theorem det_act {x : E3} (hx : x ∈ V) (v : ℝ) :
    LinearMap.det (fderiv ℝ (act V s X M N ε U v) x).toLinearMap = 1 := by
  have ht := h.mem_I hx
  have hb := h.base x hx
  set L := fderiv ℝ (act V s X M N ε U v) x with hL
  set y := act V s X M N ε U v x with hy
  obtain ⟨hyV, hys⟩ := h.act_mem hx v
  have hy' : y = X (s x) (U x + v • dir M N ε (s x)) := act_of_mem hx v
  -- the label is invariant, so `∇s(y) · L n = ∇s(x) · n`
  have hlab : ∀ n : E3, inner ℝ (gradient s y) (L n) = inner ℝ (gradient s x) n := by
    intro n
    have hsd : DifferentiableAt ℝ s y :=
      (h.frame.contDiffAt_label hyV).differentiableAt (by simp)
    have hev : s ∘ act V s X M N ε U v =ᶠ[𝓝 x] s := by
      filter_upwards [h.frame.isOpen.mem_nhds hx] with z hz
      exact (h.act_mem hz v).2
    have e := fderiv_comp x hsd (h.act_differentiableAt hsm hx v)
    rw [hev.fderiv_eq] at e
    have := congrArg (fun T => T n) e
    simp only [ContinuousLinearMap.comp_apply] at this
    rw [← fderiv_eq_inner_gradient, ← fderiv_eq_inner_gradient, this]
  have k1 := h.fderiv_act_chart hsm ht (U x) (1, 0) v
  have k2 := h.fderiv_act_chart hsm ht (U x) (0, 1) v
  rw [hb] at k1 k2
  have T := triple_map L (gradient s x) (fderiv ℝ (X (s x)) (U x) (1, 0))
    (fderiv ℝ (X (s x)) (U x) (0, 1))
  rw [k1, k2] at T
  simp only [chart_fderiv_val h.frame (h.chart ht)] at T
  rw [hb, ← hy'] at T
  rw [cross_frameField_frameField (h.frame.tangent y hyV) (h.frame.nonzero y hyV),
    cross_frameField_frameField (h.frame.tangent x hx) (h.frame.nonzero x hx),
    real_inner_smul_right, real_inner_smul_right, real_inner_comm, hlab] at T
  have hF : ‖B y‖ ^ 2 = ‖B x‖ ^ 2 := h.strength_act hx v
  rw [hF] at T
  have hΔ := chart_det_ne_zero h.frame (h.chart ht) (chart_rows (h.chart ht)).1
    (chart_rows (h.chart ht)).2
  have hc : (bval B (X (s x)) (1, 0) * cval B s (X (s x)) (0, 1) -
      bval B (X (s x)) (0, 1) * cval B s (X (s x)) (1, 0)) * (‖B x‖ ^ 2)⁻¹ *
      inner ℝ (gradient s x) (gradient s x) ≠ 0 := by
    have hn : inner ℝ (gradient s x) (gradient s x) ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h.frame.regular x hx))
    have hF0 : (‖B x‖ ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.2 (h.frame.nonzero x hx)))
    refine mul_ne_zero (mul_ne_zero ?_ hF0) hn
    simpa [bval, cval] using hΔ
  exact (mul_eq_right₀ hc).1 T.symm

omit hsm in
/-- An invariant function has zero derivative along the generator. -/
theorem fderiv_gen_eq_zero {g : E3 → ℝ} {x : E3} (hx : x ∈ V) (hg : DifferentiableAt ℝ g x)
    (hinv : ∀ w, g (act V s X M N ε U w x) = g x) :
    fderiv ℝ g x (gen B s X M N ε x) = 0 := by
  have h1 := h.act_velocity hx 0
  have hg' : HasFDerivAt g (fderiv ℝ g x) (act V s X M N ε U 0 x) := by
    rw [h.act_zero hx]; exact hg.hasFDerivAt
  have h2 := hg'.comp_hasDerivAt 0 h1
  have hfun : (g ∘ fun w => act V s X M N ε U w x) = fun _ => g x := funext hinv
  rw [hfun, h.act_zero hx] at h2
  exact h2.unique (hasDerivAt_const 0 (g x))

/-- **`[K, B] = 0`.** -/
theorem lieBracket_eq_zero {x : E3} (hx : x ∈ V) :
    VectorField.lieBracket ℝ (gen B s X M N ε) B x = 0 := by
  set H := Function.uncurry (act V s X M N ε U) with hH
  have hHc : ContDiffAt ℝ ∞ H (0, x) := h.act_contDiffAt hsm hx 0
  have hsym : IsSymmSndFDerivAt ℝ H (0, x) :=
    hHc.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])
  have hG : DifferentiableAt ℝ (fderiv ℝ H) (0, x) :=
    (hHc.fderiv_right (m := ∞) (le_of_eq rfl)).differentiableAt (by simp)
  have hHd : ∀ z ∈ V, ∀ v : ℝ, DifferentiableAt ℝ H (v, z) := fun z hz v =>
    (h.act_contDiffAt hsm hz v).differentiableAt (by simp)
  -- the time derivative of `D_x Φ_v (B x)`
  have e1 : ∀ v : ℝ, fderiv ℝ H (v, x) (0, B x) = B (act V s X M N ε U v x) := fun v => by
    rw [← fderiv_slice_snd (hHd x hx v)]; exact h.field_act hsm hx v
  have d1 : HasDerivAt (fun v : ℝ => fderiv ℝ H (v, x) (0, B x))
      (fderiv ℝ (fderiv ℝ H) (0, x) (1, 0) (0, B x)) 0 := by
    have hc : HasDerivAt (fun v : ℝ => ((v, x) : ℝ × E3)) ((1 : ℝ), (0 : E3)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_id 0) (hasDerivAt_const 0 x)
    have h1 := hG.hasFDerivAt.comp_hasDerivAt 0 hc
    exact (ContinuousLinearMap.apply ℝ E3 ((0 : ℝ), B x)).hasFDerivAt.comp_hasDerivAt 0 h1
  have d1' : HasDerivAt (fun v : ℝ => B (act V s X M N ε U v x))
      (fderiv ℝ B x (gen B s X M N ε x)) 0 := by
    have hB : HasFDerivAt B (fderiv ℝ B x) (act V s X M N ε U 0 x) := by
      rw [h.act_zero hx]
      exact ((h.frame.contDiffAt_field hx).differentiableAt (by simp)).hasFDerivAt
    have := hB.comp_hasDerivAt 0 (h.act_velocity hx 0)
    rwa [h.act_zero hx] at this
  have E1 : fderiv ℝ (fderiv ℝ H) (0, x) (1, 0) (0, B x) = fderiv ℝ B x (gen B s X M N ε x) := by
    have hfun : (fun v : ℝ => fderiv ℝ H (v, x) (0, B x)) =
        fun v => B (act V s X M N ε U v x) := funext e1
    rw [hfun] at d1
    exact d1.unique d1'
  -- the space derivative of `∂_v Φ_v |_{v = 0} = K`
  have e2 : ∀ z ∈ V, fderiv ℝ H (0, z) (1, 0) = gen B s X M N ε z := by
    intro z hz
    have h1 := hasDerivAt_slice_fst (hHd z hz 0)
    have h2 := h.act_velocity hz 0
    rw [h1.unique h2, h.act_zero hz]
  have d2 : HasFDerivAt (fun z : E3 => fderiv ℝ H (0, z) (1, 0))
      ((ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).comp
        ((fderiv ℝ (fderiv ℝ H) (0, x)).comp
          ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)))) x := by
    have hδ : HasFDerivAt (fun z : E3 => ((0 : ℝ), z))
        ((0 : E3 →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E3)) x :=
      (hasFDerivAt_const 0 x).prodMk (hasFDerivAt_id x)
    have h1 := hG.hasFDerivAt.comp x hδ
    exact (ContinuousLinearMap.apply ℝ E3 ((1 : ℝ), (0 : E3))).hasFDerivAt.comp x h1
  have hev : gen B s X M N ε =ᶠ[𝓝 x] fun z : E3 => fderiv ℝ H (0, z) (1, 0) := by
    filter_upwards [h.frame.isOpen.mem_nhds hx] with z hz
    exact (e2 z hz).symm
  have E2 : fderiv ℝ (gen B s X M N ε) x (B x) = fderiv ℝ (fderiv ℝ H) (0, x) (0, B x) (1, 0) := by
    rw [(d2.congr_of_eventuallyEq hev).fderiv]
    simp
  rw [VectorField.lieBracket, E2, ← hsym, E1, sub_self]

end

/-- The current is tangent to the leaves: `∇s · curl B = 0`. -/
theorem inner_gradient_curl (h : Setting V B p s I X M N ε U) {x : E3} (hx : x ∈ V) :
    inner ℝ (gradient s x) (curl B x) = 0 := by
  have ht := h.mem_I hx
  have hb := h.base x hx
  have hB := h.frame.nonzero x hx
  obtain ⟨w, hw1, hw2⟩ := exists_val h.frame (h.chart ht) 0 (‖B x‖ ^ 2)
  have hZ : cross (gradient s x) (B x) = fderiv ℝ (X (s x)) (U x) w := by
    rw [chart_fderiv_val h.frame (h.chart ht), hw1, hw2, hb]
    exact crossField_eq_frameField hB
  have hpd : DifferentiableAt ℝ p (X (s x) (U x)) := by
    rw [hb]
    exact (h.band.equilibrium.pressure_smooth.contDiffAt
      (h.frame.isOpen.mem_nhds hx)).differentiableAt (by simp)
  have hconst : p ∘ X (s x) = fun _ => p x := funext fun u =>
    h.band.label.pressure (s x) ht _ (chart_mem (h.chart ht) u) x ⟨hx, rfl⟩
  have e := fderiv_comp (U x) hpd (chart_differentiable (h.chart ht) (U x))
  rw [hconst, fderiv_fun_const] at e
  have e' := congrArg (fun T => T w) e
  simp only [Pi.zero_apply, zero_apply, ContinuousLinearMap.comp_apply] at e'
  rw [hb, ← hZ, fderiv_eq_inner_gradient, ← h.band.equilibrium.balance x hx,
    inner_cross_cross] at e'
  have hBn := h.frame.tangent x hx
  rw [hBn, mul_zero, sub_zero, real_inner_self_eq_norm_sq] at e'
  have hF : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB)
  rw [real_inner_comm]
  exact (mul_eq_zero.1 e'.symm).resolve_right hF

/-- **`div K = 0`.** -/
theorem divergence_eq_zero (h : Setting V B p s I X M N ε U)
    {x : E3} (hx : x ∈ V) : divergence (gen B s X M N ε) x = 0 := by
  set A := profA B X M N ε
  set a := profa B s X M N ε
  have hsx : ContDiffAt ℝ ∞ s x := h.frame.contDiffAt_label hx
  have hBx : ContDiffAt ℝ ∞ B x := h.frame.contDiffAt_field hx
  have hIx : I ∈ 𝓝 (s x) := h.band.label.interval_open.mem_nhds (h.mem_I hx)
  have hAd : DifferentiableAt ℝ A (s x) :=
    (h.pairing_smooth'.contDiffAt hIx).differentiableAt (by simp)
  have had : DifferentiableAt ℝ a (s x) :=
    (h.speed_smooth'.contDiffAt hIx).differentiableAt (by simp)
  have hsd : DifferentiableAt ℝ s x := hsx.differentiableAt (by simp)
  have hAs : DifferentiableAt ℝ (fun y => A (s y)) x := hAd.comp x hsd
  have has : DifferentiableAt ℝ (fun y => a (s y)) x := had.comp x hsd
  have hBd : DifferentiableAt ℝ B x := hBx.differentiableAt (by simp)
  have hgd : DifferentiableAt ℝ (gradient s) x :=
    (contDiffAt_gradient (n := ∞) hsx).differentiableAt (by simp)
  have hZd : DifferentiableAt ℝ (fun y => cross (gradient s y) (B y)) x :=
    (contDiffAt_cross (contDiffAt_gradient hsx) hBx).differentiableAt (by simp)
  have hB0 := h.frame.nonzero x hx
  have hF0 : ‖B x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hB0)
  have hFd : DifferentiableAt ℝ (fun y => ‖B y‖ ^ 2) x := (hBx.norm_sq ℝ).differentiableAt (by simp)
  have hfd : DifferentiableAt ℝ (fun y => (‖B y‖ ^ 2)⁻¹) x := hFd.inv hF0
  have hY1 : DifferentiableAt ℝ (fun y => A (s y) • B y) x := hAs.smul hBd
  have hY2 : DifferentiableAt ℝ (fun y => a (s y) • cross (gradient s y) (B y)) x := has.smul hZd
  have hY12 : DifferentiableAt ℝ
      (fun y => A (s y) • B y + a (s y) • cross (gradient s y) (B y)) x := hY1.add hY2
  have hgen : gen B s X M N ε = fun y => (‖B y‖ ^ 2)⁻¹ •
      (A (s y) • B y + a (s y) • cross (gradient s y) (B y)) := rfl
  -- the derivative of `|B|⁻²` along `K` vanishes
  have hfK : fderiv ℝ (fun y => (‖B y‖ ^ 2)⁻¹) x (gen B s X M N ε x) = 0 :=
    h.fderiv_gen_eq_zero hx hfd fun w => by
      have := h.strength_act hx w
      simp only [strengthSq] at this
      rw [this]
  have hY : A (s x) • B x + a (s x) • cross (gradient s x) (B x) =
      ‖B x‖ ^ 2 • gen B s X M N ε x := (normSq_smul_frameField hB0 _ _).symm
  have hBn : inner ℝ (gradient s x) (B x) = 0 := by
    rw [real_inner_comm]; exact h.frame.tangent x hx
  have hZn : inner ℝ (gradient s x) (cross (gradient s x) (B x)) = 0 := by
    rw [real_inner_comm]; exact inner_cross_self_left _ _
  rw [hgen, divergence_smul hfd hY12, divergence_add hY1 hY2, divergence_smul hAs hBd,
    divergence_smul has hZd, divergence_cross hgd hBd,
    curl_gradient_eq_zero (hsx.of_le (WithTop.coe_le_coe.2 le_top)),
    h.band.equilibrium.solenoidal x hx, fderiv_comp_label hAd hsd hBn,
    fderiv_comp_label had hsd hZn, h.inner_gradient_curl hx]
  simp only [hY, map_smul, hfK, smul_zero, inner_zero_right]
  ring

end Setting

end QS.RegularAction
