module

public import QS.Defs.FlatCollar
public import QS.Lib.SmoothFlowCompact
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.ZeroJoinFrame
import QS.Proofs.ZeroJoinReference
import QS.Proofs.PropagateFlow
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Construction of a product chart for a rotational join.

For a compact rotation-invariant set `S` (the join), a rotation-invariant collar `W ⊇ S` off the
axis, and a smooth rotation-invariant `f` on `W` (the rotation mean `ψ̄`) with `f = 0` on `S`,
`df ≠ 0` on `W` and `∇f` equivariant: given a meridian `γ` of `S` by arclength in a half-plane
(`IsMeridian`), the map `χ(ψ, m, φ) = T_φ Fl^X_ψ(γ(m))` with `X = ∇f/|∇f|²` is a product
chart for `|ψ| ≤ ε` (`isChart_of_meridian`).

* The flow exists for a uniform time near `S` (`exists_isFlow_of_compact`), and for `|ψ| ≤ ε`
  it keeps `S` in its domain (`exists_tube`).
* `f ∘ Fl_ψ = f + ψ` (first integral), `T_φ ∘ Fl_ψ = Fl_ψ ∘ T_φ` on `S` (uniqueness, `X` is
  equivariant), so `DFl_ψ (R) = R ∘ Fl_ψ` on `S`; `DFl_ψ (X) = X ∘ Fl_ψ`.
* `dχ (a, b, c) = Q_φ DFl_ψ (a X + b γ' + c R)`, injective since `DFl_ψ` is
  (`injective_fderiv_of_isFlow`), `df (X) = 1`, `df (γ') = df (R) = 0`, `⟨R, γ'⟩ = 0`. -/

public section

namespace QS.FlatFrontierChart

open Set Filter Topology QS.SmoothFlow
open scoped ContDiff

/-- A meridian of the rotation-invariant set `S`, by arclength, in the half-plane through the
unit vector `a ⊥ e`: its rotations cover `S`, with fibers `(L ℤ) × (2π ℤ)`. -/
structure IsMeridian (o e : E3) (S : Set E3) (γ : ℝ → E3) (L : ℝ) (a : E3) : Prop where
  length : 0 < L
  unit : ‖a‖ = 1
  perp : inner ℝ a e = 0
  smooth : ContDiff ℝ ∞ γ
  speed : ∀ m, ‖deriv γ m‖ = 1
  plane : ∀ m, ∃ r z : ℝ, 0 < r ∧ γ m = o + r • a + z • e
  mem : ∀ m, γ m ∈ S
  cover : ∀ x ∈ S, ∃ m φ : ℝ, x = rotatePoint o e φ (γ m)
  fibers : ∀ m m' φ φ' : ℝ, rotatePoint o e φ (γ m) = rotatePoint o e φ' (γ m') ↔
    (∃ i : ℤ, m - m' = i * L) ∧ SameAngle φ φ'

/-- The chart conditions of `IsProductChart` for a set `S`, a collar `W` and a function `f`. -/
structure IsChart (o e : E3) (S W : Set E3) (f : E3 → ℝ) (χ : ℝ × ℝ × ℝ → E3) (L ε : ℝ) :
    Prop where
  width : 0 < ε
  length : 0 < L
  chart : ∀ u : ℝ × ℝ × ℝ, u.1 ∈ Icc (-ε) ε → ContDiffAt ℝ ∞ χ u ∧
    Function.Bijective (fderiv ℝ χ u) ∧ χ u ∈ W ∧ f (χ u) = u.1 ∧ gradient f (χ u) ≠ 0
  fibers : ∀ u v : ℝ × ℝ × ℝ, u.1 ∈ Icc (-ε) ε → v.1 ∈ Icc (-ε) ε → (χ u = χ v ↔
    u.1 = v.1 ∧ (∃ i : ℤ, u.2.1 - v.2.1 = (i : ℝ) * L) ∧ SameAngle u.2.2 v.2.2)
  central : χ '' FlatCollar.strip 0 = S
  meridian : ∃ a : E3, ‖a‖ = 1 ∧ inner ℝ a e = 0 ∧
    ∀ m : ℝ, ‖deriv (fun z => χ (0, z, 0)) m‖ = 1 ∧
      ∃ r z : ℝ, 0 < r ∧ χ (0, m, 0) = o + r • a + z • e
  rotation : ∀ r ∈ Icc (-ε) ε, ∀ m φ : ℝ, χ (r, m, φ) = rotatePoint o e φ (χ (r, m, 0))
  flow : ∀ u : ℝ × ℝ × ℝ, u.1 ∈ Icc (-ε) ε →
    fderiv ℝ χ u (1, 0, 0) = (‖gradient f (χ u)‖ ^ 2)⁻¹ • gradient f (χ u)

/-! ### The field `∇f/|∇f|²` -/

/-- The field `X = ∇f/|∇f|²`, with `df(X) = 1`. -/
@[expose] noncomputable def unitGrad (f : E3 → ℝ) (y : E3) : E3 :=
  (‖gradient f y‖ ^ 2)⁻¹ • gradient f y

theorem gradient_ne_zero_of_fderiv {f : E3 → ℝ} {y : E3} (h : fderiv ℝ f y ≠ 0) :
    gradient f y ≠ 0 := by
  intro hg
  apply h
  ext w
  rw [fderiv_eq_inner_gradient, hg, inner_zero_left]
  rfl

theorem fderiv_unitGrad {f : E3 → ℝ} {y : E3} (h : fderiv ℝ f y ≠ 0) :
    fderiv ℝ f y (unitGrad f y) = 1 := by
  have hg := gradient_ne_zero_of_fderiv h
  rw [fderiv_eq_inner_gradient, unitGrad, inner_smul_right, real_inner_self_eq_norm_sq]
  have : ‖gradient f y‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hg)
  field_simp

theorem contDiffOn_unitGrad {f : E3 → ℝ} {W : Set E3} (hf : ContDiffOn ℝ ∞ f W) (hW : IsOpen W)
    (hreg : ∀ y ∈ W, fderiv ℝ f y ≠ 0) : ContDiffOn ℝ ∞ (unitGrad f) W := by
  have hg : ContDiffOn ℝ ∞ (gradient f) W := contDiffOn_gradient hf hW
  have hn : ContDiffOn ℝ ∞ (fun y => ‖gradient f y‖ ^ 2) W := hg.norm_sq ℝ
  refine (hn.inv fun y hy => ?_).smul hg
  exact pow_ne_zero _ (norm_ne_zero_iff.2 (gradient_ne_zero_of_fderiv (hreg y hy)))

theorem unitGrad_rotate {o e : E3} (he : ‖e‖ = 1) {f : E3 → ℝ} {y : E3} {φ : ℝ}
    (h : gradient f (rotatePoint o e φ y) = rotateVector e φ (gradient f y)) :
    unitGrad f (rotatePoint o e φ y) = rotateVector e φ (unitGrad f y) := by
  rw [unitGrad, unitGrad, h, norm_rotateVector he, rotateVector_smul]

/-! ### Small helpers -/

theorem rotatePoint_sameAngle (o e : E3) {φ φ' : ℝ} (h : SameAngle φ φ') (x : E3) :
    rotatePoint o e φ x = rotatePoint o e φ' x := by
  obtain ⟨k, hk⟩ := h
  have hp : Function.Periodic (fun v => rotatePoint o e v x) (2 * Real.pi) :=
    fun v => rotatePoint_add_two_pi o e v x
  have := (hp.int_mul k) φ'
  rw [show φ = φ' + k * (2 * Real.pi) by linarith, this]

theorem fderiv_apply_eq_of_line {F : ℝ × ℝ × ℝ → E3} {u v : ℝ × ℝ × ℝ} {w : E3}
    (hF : DifferentiableAt ℝ F u) (h : HasDerivAt (fun t : ℝ => F (u + t • v)) w 0) :
    fderiv ℝ F u v = w := by
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
  have hF' : HasFDerivAt F (fderiv ℝ F u) (u + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]; exact hF.hasFDerivAt
  exact (hF'.comp_hasDerivAt (0 : ℝ) hl).unique h

theorem finrank_prod3 : Module.finrank ℝ (ℝ × ℝ × ℝ) = Module.finrank ℝ E3 := by
  simp [Module.finrank_prod]

/-- The chart map `χ(ψ, m, φ) = T_φ Fl(ψ, γ(m))`. -/
@[expose] noncomputable def chartMap (o e : E3) (Fl : ℝ × E3 → E3) (γ : ℝ → E3) (u : ℝ × ℝ × ℝ) : E3 :=
  rotatePoint o e u.2.2 (Fl (u.1, γ u.2.1))

/-! ### The hypotheses and the flow -/

/-- The hypotheses on the join `S`, the collar `W` and the mean `f`. -/
structure ChartHyp (o e : E3) (S W : Set E3) (f : E3 → ℝ) : Prop where
  unit : ‖e‖ = 1
  compact : IsCompact S
  inv : ∀ x ∈ S, ∀ φ : ℝ, rotatePoint o e φ x ∈ S
  isOpen : IsOpen W
  sub : S ⊆ W
  stable : ∀ y ∈ W, ∀ φ : ℝ, rotatePoint o e φ y ∈ W
  axis : ∀ y ∈ W, rotationField o e y ≠ 0
  smooth : ContDiffOn ℝ ∞ f W
  f_inv : ∀ y : E3, ∀ φ : ℝ, f (rotatePoint o e φ y) = f y
  zero : ∀ x ∈ S, f x = 0
  reg : ∀ y ∈ W, fderiv ℝ f y ≠ 0
  eqv : ∀ y ∈ W, ∀ φ : ℝ, gradient f (rotatePoint o e φ y) = rotateVector e φ (gradient f y)

/-- A flow of `∇f/|∇f|²` on `(-ε₁, ε₁) × N`, `S ⊆ N`, keeping `S` in `N` for `|τ| ≤ ε`. -/
structure ChartFlow (S W N : Set E3) (f : E3 → ℝ) (Fl : ℝ × E3 → E3) (ε₁ ε : ℝ) : Prop where
  pos : 0 < ε
  lt : ε < ε₁
  isOpen : IsOpen N
  sub : S ⊆ N
  flow : IsFlow (unitGrad f) W Fl (-ε₁) ε₁ N
  tube : ∀ τ ∈ Icc (-ε) ε, ∀ x ∈ S, Fl (τ, x) ∈ N

variable {o e : E3} {S W N : Set E3} {f : E3 → ℝ} {Fl : ℝ × E3 → E3} {ε₁ ε : ℝ}

namespace ChartHyp

theorem X_smooth (H : ChartHyp o e S W f) : ContDiffOn ℝ ∞ (unitGrad f) W :=
  contDiffOn_unitGrad H.smooth H.isOpen H.reg

theorem X_one (H : ChartHyp o e S W f) : ∀ y ∈ W, ContDiffAt ℝ 1 (unitGrad f) y := fun y hy =>
  (H.X_smooth.contDiffAt (H.isOpen.mem_nhds hy)).of_le (by exact_mod_cast le_top)

theorem X_rot (H : ChartHyp o e S W f) {y : E3} (hy : y ∈ W) (φ : ℝ) :
    unitGrad f (rotatePoint o e φ y) = rotateVector e φ (unitGrad f y) :=
  unitGrad_rotate H.unit (H.eqv y hy φ)

theorem hasFDerivAt (H : ChartHyp o e S W f) {y : E3} (hy : y ∈ W) :
    HasFDerivAt f (fderiv ℝ f y) y :=
  ((H.smooth.contDiffAt (H.isOpen.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

theorem exists_chartFlow (H : ChartHyp o e S W f) :
    ∃ (N : Set E3) (Fl : ℝ × E3 → E3) (ε₁ ε : ℝ), ChartFlow S W N f Fl ε₁ ε := by
  obtain ⟨ε₁, hε₁, N, hN, hSN, Fl, hFl⟩ :=
    exists_isFlow_of_compact H.isOpen H.X_one H.compact H.sub
  have hab : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ := ⟨by linarith, hε₁⟩
  have hFls : ContDiffOn ℝ ∞ Fl (Ioo (-ε₁) ε₁ ×ˢ N) :=
    contDiffOn_infty_of_isFlow H.isOpen H.X_smooth hN hab hFl
  obtain ⟨ε, hε, hεε₁, htube⟩ := exists_tube hε₁ hN H.compact hSN hFl hFls.continuousOn
  exact ⟨N, Fl, ε₁, ε, hε, hεε₁, hN, hSN, hFl, htube⟩

end ChartHyp

namespace ChartFlow

theorem pos₁ (F : ChartFlow S W N f Fl ε₁ ε) : 0 < ε₁ := F.pos.trans F.lt

theorem zero_mem (F : ChartFlow S W N f Fl ε₁ ε) : (0 : ℝ) ∈ Ioo (-ε₁) ε₁ :=
  ⟨by linarith [F.pos₁], F.pos₁⟩

theorem mem_Ioo (F : ChartFlow S W N f Fl ε₁ ε) {τ : ℝ} (hτ : τ ∈ Icc (-ε) ε) :
    τ ∈ Ioo (-ε₁) ε₁ :=
  ⟨by linarith [hτ.1, F.lt], by linarith [hτ.2, F.lt]⟩

theorem smooth (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) :
    ContDiffOn ℝ ∞ Fl (Ioo (-ε₁) ε₁ ×ˢ N) :=
  contDiffOn_infty_of_isFlow H.isOpen H.X_smooth F.isOpen F.zero_mem F.flow

theorem mem_W (F : ChartFlow S W N f Fl ε₁ ε) {τ : ℝ} (hτ : τ ∈ Ioo (-ε₁) ε₁) {y : E3}
    (hy : y ∈ N) : Fl (τ, y) ∈ W :=
  ((F.flow y hy).2 τ hτ).1

theorem differentiableAt (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) {τ : ℝ}
    (hτ : τ ∈ Ioo (-ε₁) ε₁) {y : E3} (hy : y ∈ N) :
    DifferentiableAt ℝ (fun z => Fl (τ, z)) y := by
  have h1 : DifferentiableAt ℝ Fl (τ, y) :=
    ((F.smooth H).contDiffAt ((isOpen_Ioo.prod F.isOpen).mem_nhds ⟨hτ, hy⟩)).differentiableAt
      (by simp)
  exact h1.comp y ((differentiableAt_const _).prodMk differentiableAt_id)

/-- The first integral `f ∘ Fl_τ = f + τ`. -/
theorem first (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) {y : E3} (hy : y ∈ N)
    {τ : ℝ} (hτ : τ ∈ Ioo (-ε₁) ε₁) : f (Fl (τ, y)) = f y + τ := by
  have := F.flow.first_integral F.zero_mem (fun z hz => H.hasFDerivAt hz)
    (fun z hz => fderiv_unitGrad (H.reg z hz)) hy hτ
  simpa using this

/-- The flow commutes with the rotations on `S`. -/
theorem equiv (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) {y : E3} (hy : y ∈ S)
    (φ : ℝ) {τ : ℝ} (hτ : τ ∈ Ioo (-ε₁) ε₁) :
    rotatePoint o e φ (Fl (τ, y)) = Fl (τ, rotatePoint o e φ y) := by
  have hy' : rotatePoint o e φ y ∈ N := F.sub (H.inv y hy φ)
  refine eqOn_Ioo_of_ode H.X_one F.zero_mem (f := fun τ => rotatePoint o e φ (Fl (τ, y)))
    (g := fun τ => Fl (τ, rotatePoint o e φ y)) (fun t ht => ?_)
    (fun t ht => ⟨((F.flow _ hy').2 t ht).2, ((F.flow _ hy').2 t ht).1⟩) ?_ hτ
  · obtain ⟨hm, hd⟩ := (F.flow y (F.sub hy)).2 t ht
    refine ⟨?_, H.stable _ hm φ⟩
    have := (hasFDerivAt_rotatePoint o e φ _).comp_hasDerivAt t hd
    rw [rotateCLM_apply, ← H.X_rot hm φ] at this
    exact this
  · simp only [(F.flow y (F.sub hy)).1, (F.flow _ hy').1]

/-- `DFl_τ (R) = R ∘ Fl_τ` on `S`. -/
theorem fderiv_rotationField (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) {y : E3}
    (hy : y ∈ S) {τ : ℝ} (hτ : τ ∈ Ioo (-ε₁) ε₁) :
    fderiv ℝ (fun z => Fl (τ, z)) y (rotationField o e y) = rotationField o e (Fl (τ, y)) := by
  have h1 : HasDerivAt (fun φ => rotatePoint o e φ (Fl (τ, y)))
      (rotationField o e (Fl (τ, y))) 0 := by
    have := hasDerivAt_rotatePoint (o := o) H.unit (Fl (τ, y)) 0
    rwa [rotatePoint_zero] at this
  have hd : HasFDerivAt (fun z => Fl (τ, z)) (fderiv ℝ (fun z => Fl (τ, z)) y)
      (rotatePoint o e 0 y) := by
    rw [rotatePoint_zero]; exact (F.differentiableAt H hτ (F.sub hy)).hasFDerivAt
  have hr := hasDerivAt_rotatePoint (o := o) H.unit y 0
  rw [rotatePoint_zero] at hr
  have h2 := hd.comp_hasDerivAt (0 : ℝ) hr
  have heq : (fun φ => rotatePoint o e φ (Fl (τ, y))) =
      (fun z => Fl (τ, z)) ∘ fun φ => rotatePoint o e φ y :=
    funext fun φ => F.equiv H hy φ hτ
  rw [heq] at h1
  exact h2.unique h1

/-- The inverse flow on `S`. -/
theorem inv (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε) {y : E3} (hy : y ∈ S)
    {τ : ℝ} (hτ : τ ∈ Icc (-ε) ε) : Fl (-τ, Fl (τ, y)) = y := by
  have hτ' : -τ ∈ Ioo (-ε₁) ε₁ := ⟨by linarith [hτ.2, F.lt], by linarith [hτ.1, F.lt]⟩
  have h := F.flow.add_time H.X_one F.zero_mem (F.sub hy) (F.mem_Ioo hτ) (F.tube τ hτ y hy) hτ'
    (by simpa using F.zero_mem)
  rw [neg_add_cancel, (F.flow y (F.sub hy)).1] at h
  exact h.symm

end ChartFlow

/-! ### The chart map -/

theorem chartMap_apply (o e : E3) (Fl : ℝ × E3 → E3) (γ : ℝ → E3) (u : ℝ × ℝ × ℝ) :
    chartMap o e Fl γ u = rotatePoint o e u.2.2 (Fl (u.1, γ u.2.1)) := rfl

section Chart

variable {γ : ℝ → E3} {L : ℝ} {a : E3}

theorem chartMap_zero (F : ChartFlow S W N f Fl ε₁ ε) (hγ : IsMeridian o e S γ L a) (m φ : ℝ) :
    chartMap o e Fl γ (0, m, φ) = rotatePoint o e φ (γ m) := by
  rw [chartMap_apply, (F.flow _ (F.sub (hγ.mem m))).1]

theorem contDiffAt_chartMap (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε)
    (hγ : IsMeridian o e S γ L a) {u : ℝ × ℝ × ℝ} (hu : u.1 ∈ Icc (-ε) ε) :
    ContDiffAt ℝ ∞ (chartMap o e Fl γ) u := by
  have hFlat : ContDiffAt ℝ ∞ Fl (u.1, γ u.2.1) :=
    (F.smooth H).contDiffAt ((isOpen_Ioo.prod F.isOpen).mem_nhds
      ⟨F.mem_Ioo hu, F.sub (hγ.mem _)⟩)
  have hin : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => (v.1, γ v.2.1)) u :=
    contDiffAt_fst.prodMk (hγ.smooth.contDiffAt.comp u (contDiffAt_snd.fst))
  have h1 : ContDiffAt ℝ ∞ (fun v : ℝ × ℝ × ℝ => (Fl (v.1, γ v.2.1), v.2.2)) u :=
    (hFlat.comp u hin).prodMk contDiffAt_snd.snd
  have h2 := (contDiff_rotatePoint_uncurry o e).contDiffAt.comp u h1
  exact h2

theorem fderiv_chartMap_one (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε)
    (hγ : IsMeridian o e S γ L a) {ψ m φ : ℝ} (hu : ψ ∈ Icc (-ε) ε) :
    fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) (1, 0, 0) =
      unitGrad f (chartMap o e Fl γ (ψ, m, φ)) := by
  have hψ := F.mem_Ioo hu
  apply fderiv_apply_eq_of_line
    ((contDiffAt_chartMap H F hγ (u := (ψ, m, φ)) hu).differentiableAt (by simp))
  have hline : (fun t : ℝ => chartMap o e Fl γ ((ψ, m, φ) + t • ((1 : ℝ), (0 : ℝ), (0 : ℝ)))) =
      fun t => rotatePoint o e φ (Fl (ψ + t, γ m)) := by
    funext t; simp [chartMap_apply]
  rw [hline]
  have h := HasDerivAt.comp_const_add (f := fun t => Fl (t, γ m)) ψ 0
    (by rw [add_zero]; exact ((F.flow _ (F.sub (hγ.mem m))).2 ψ hψ).2)
  have := (hasFDerivAt_rotatePoint o e φ _).comp_hasDerivAt (0 : ℝ) h
  rw [rotateCLM_apply, ← H.X_rot (F.mem_W hψ (F.sub (hγ.mem m))) φ] at this
  exact this

theorem fderiv_chartMap_two (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε)
    (hγ : IsMeridian o e S γ L a) {ψ m φ : ℝ} (hu : ψ ∈ Icc (-ε) ε) :
    fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) (0, 1, 0) =
      rotateVector e φ (fderiv ℝ (fun z => Fl (ψ, z)) (γ m) (deriv γ m)) := by
  have hψ := F.mem_Ioo hu
  apply fderiv_apply_eq_of_line
    ((contDiffAt_chartMap H F hγ (u := (ψ, m, φ)) hu).differentiableAt (by simp))
  have hline : (fun t : ℝ => chartMap o e Fl γ ((ψ, m, φ) + t • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))) =
      fun t => rotatePoint o e φ (Fl (ψ, γ (m + t))) := by
    funext t; simp [chartMap_apply]
  rw [hline]
  have hγd : HasDerivAt γ (deriv γ m) m := (hγ.smooth.differentiable (by simp) m).hasDerivAt
  have hg : HasDerivAt (fun t => γ (m + t)) (deriv γ m) 0 :=
    HasDerivAt.comp_const_add (f := γ) m 0 (by rw [add_zero]; exact hγd)
  have hd : HasFDerivAt (fun z => Fl (ψ, z)) (fderiv ℝ (fun z => Fl (ψ, z)) (γ m))
      (γ (m + 0)) := by
    rw [add_zero]; exact (F.differentiableAt H hψ (F.sub (hγ.mem m))).hasFDerivAt
  have h2 := hd.comp_hasDerivAt (0 : ℝ) hg
  have := (hasFDerivAt_rotatePoint o e φ _).comp_hasDerivAt (0 : ℝ) h2
  rw [rotateCLM_apply] at this
  exact this

theorem fderiv_chartMap_three (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε)
    (hγ : IsMeridian o e S γ L a) {ψ m φ : ℝ} (hu : ψ ∈ Icc (-ε) ε) :
    fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) (0, 0, 1) =
      rotationField o e (chartMap o e Fl γ (ψ, m, φ)) := by
  apply fderiv_apply_eq_of_line
    ((contDiffAt_chartMap H F hγ (u := (ψ, m, φ)) hu).differentiableAt (by simp))
  have hline : (fun t : ℝ => chartMap o e Fl γ ((ψ, m, φ) + t • ((0 : ℝ), (0 : ℝ), (1 : ℝ)))) =
      fun t => rotatePoint o e (φ + t) (Fl (ψ, γ m)) := by
    funext t; simp [chartMap_apply]
  rw [hline]
  have h := HasDerivAt.comp_const_add (f := fun w => rotatePoint o e w (Fl (ψ, γ m))) φ 0
    (by rw [add_zero]; exact hasDerivAt_rotatePoint H.unit _ φ)
  simpa [chartMap_apply] using h

/-- `⟨R(γ m), γ'(m)⟩ = 0`: the meridian lies in a half-plane through the axis. -/
theorem inner_rotationField_deriv (hγ : IsMeridian o e S γ L a) (m : ℝ) :
    inner ℝ (rotationField o e (γ m)) (deriv γ m) = 0 := by
  have hγd : ∀ t, HasDerivAt γ (deriv γ t) t := fun t =>
    (hγ.smooth.differentiable (by simp) t).hasDerivAt
  set n := cross e a with hn
  have hplane : ∀ t, inner ℝ n (γ t - o) = 0 := by
    intro t
    obtain ⟨r, z, -, hrz⟩ := hγ.plane t
    rw [hrz, add_assoc, add_sub_cancel_left, inner_add_right, inner_smul_right,
      inner_smul_right, hn, inner_cross_self_right, inner_cross_self_left]
    ring
  have h1 : HasDerivAt (fun t => inner ℝ n (γ t - o)) (inner ℝ n (deriv γ m)) m := by
    have := (hasDerivAt_const m n).inner ℝ ((hγd m).sub_const o)
    simpa using this
  have h2 : HasDerivAt (fun t => inner ℝ n (γ t - o)) 0 m := by
    have : (fun t => inner ℝ n (γ t - o)) = fun _ => 0 := funext hplane
    rw [this]; exact hasDerivAt_const m 0
  have hn0 : inner ℝ n (deriv γ m) = 0 := h1.unique h2
  obtain ⟨r, z, -, hrz⟩ := hγ.plane m
  have hR : rotationField o e (γ m) = r • n := by
    rw [rotationField, hrz, add_assoc, add_sub_cancel_left, cross_add_right',
      cross_smul_right', cross_smul_right', cross_self_eq_zero, smul_zero, add_zero]
  rw [hR, inner_smul_left, hn0]
  simp

theorem injective_fderiv_chartMap (H : ChartHyp o e S W f) (F : ChartFlow S W N f Fl ε₁ ε)
    (hγ : IsMeridian o e S γ L a) {ψ m φ : ℝ} (hu : ψ ∈ Icc (-ε) ε) :
    Function.Injective (fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ)) := by
  have hψ := F.mem_Ioo hu
  have hyS : γ m ∈ S := hγ.mem m
  have hyW : γ m ∈ W := H.sub hyS
  have hDinj : Function.Injective (fderiv ℝ (fun z => Fl (ψ, z)) (γ m)) :=
    injective_fderiv_of_isFlow H.isOpen H.X_smooth F.pos₁ F.isOpen F.flow hψ (F.sub hyS)
      (F.tube ψ hu _ hyS)
  have hDX : fderiv ℝ (fun z => Fl (ψ, z)) (γ m) (unitGrad f (γ m)) =
      unitGrad f (Fl (ψ, γ m)) :=
    fderiv_flow_field H.isOpen H.X_smooth F.pos₁ F.isOpen F.flow hψ (F.sub hyS)
  -- the three columns
  have c1 : fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) (1, 0, 0) =
      rotateVector e φ (fderiv ℝ (fun z => Fl (ψ, z)) (γ m) (unitGrad f (γ m))) := by
    rw [fderiv_chartMap_one H F hγ hu, hDX, chartMap_apply,
      H.X_rot (F.mem_W hψ (F.sub hyS))]
  have c2 := fderiv_chartMap_two H F hγ (m := m) (φ := φ) hu
  have c3 : fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) (0, 0, 1) =
      rotateVector e φ (fderiv ℝ (fun z => Fl (ψ, z)) (γ m) (rotationField o e (γ m))) := by
    rw [fderiv_chartMap_three H F hγ hu, F.fderiv_rotationField H hyS hψ, chartMap_apply]
    exact rotationField_equivariant o e _ φ
  -- the derivative of `f` on the three directions at `γ m`
  have g1 : inner ℝ (gradient f (γ m)) (unitGrad f (γ m)) = 1 := by
    rw [← fderiv_eq_inner_gradient]; exact fderiv_unitGrad (H.reg _ hyW)
  have g2 : inner ℝ (gradient f (γ m)) (deriv γ m) = 0 := by
    rw [← fderiv_eq_inner_gradient]
    have hγd : HasDerivAt γ (deriv γ m) m := (hγ.smooth.differentiable (by simp) m).hasDerivAt
    have h1 := (H.hasFDerivAt hyW).comp_hasDerivAt m hγd
    have h2 : HasDerivAt (f ∘ γ) 0 m := by
      have : f ∘ γ = fun _ => 0 := funext fun t => H.zero _ (hγ.mem t)
      rw [this]; exact hasDerivAt_const m 0
    exact h1.unique h2
  have g3 : inner ℝ (gradient f (γ m)) (rotationField o e (γ m)) = 0 := by
    rw [← fderiv_eq_inner_gradient]
    have hr := hasDerivAt_rotatePoint (o := o) H.unit (γ m) 0
    have hd : HasFDerivAt f (fderiv ℝ f (γ m)) (rotatePoint o e 0 (γ m)) := by
      rw [rotatePoint_zero]; exact H.hasFDerivAt hyW
    have h1 := hd.comp_hasDerivAt (0 : ℝ) hr
    rw [rotatePoint_zero] at h1
    have h2 : HasDerivAt (f ∘ fun w => rotatePoint o e w (γ m)) 0 0 := by
      have : (f ∘ fun w => rotatePoint o e w (γ m)) = fun _ => f (γ m) :=
        funext fun w => H.f_inv (γ m) w
      rw [this]; exact hasDerivAt_const 0 (f (γ m))
    exact h1.unique h2
  have hRγ := inner_rotationField_deriv hγ m
  -- injectivity
  set D := fderiv ℝ (fun z => Fl (ψ, z)) (γ m) with hD
  set ℓ := fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) with hℓ
  suffices hker : ∀ w : ℝ × ℝ × ℝ, ℓ w = 0 → w = 0 by
    intro p q hpq
    exact sub_eq_zero.1 (hker (p - q) (by rw [map_sub, hpq, sub_self]))
  rintro ⟨α, β, κ⟩ hpq
  have hsplit : ((α, β, κ) : ℝ × ℝ × ℝ) =
      α • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + β • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) +
        κ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : ℓ (α, β, κ) = rotateVector e φ
      (D (α • unitGrad f (γ m) + β • deriv γ m + κ • rotationField o e (γ m))) := by
    rw [hsplit, map_add, map_add, map_smul, map_smul, map_smul, c1, c2, c3, map_add, map_add,
      map_smul, map_smul, map_smul, rotateVector_add, rotateVector_add, rotateVector_smul,
      rotateVector_smul, rotateVector_smul]
  have hw : α • unitGrad f (γ m) + β • deriv γ m + κ • rotationField o e (γ m) = 0 := by
    apply hDinj
    rw [map_zero, ← norm_eq_zero, ← norm_rotateVector H.unit φ, ← hval, hpq, norm_zero]
  have hα : α = 0 := by
    have := congrArg (fun v => inner ℝ (gradient f (γ m)) v) hw
    simp only [inner_add_right, inner_smul_right, g1, g2, g3, inner_zero_right] at this
    linarith
  have hκ : κ = 0 := by
    have := congrArg (fun v => inner ℝ (rotationField o e (γ m)) v) hw
    simp only [hα, zero_smul, zero_add, inner_add_right, inner_smul_right, hRγ,
      inner_zero_right, real_inner_self_eq_norm_sq] at this
    have hR0 : ‖rotationField o e (γ m)‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.2 (H.axis _ hyW))
    rcases mul_eq_zero.1 (by linarith : κ * ‖rotationField o e (γ m)‖ ^ 2 = 0) with h | h
    · exact h
    · exact absurd h hR0
  have hβ : β = 0 := by
    simp only [hα, hκ, zero_smul, zero_add, add_zero] at hw
    have := congrArg norm hw
    rw [norm_smul, hγ.speed m, mul_one, norm_zero, Real.norm_eq_abs, abs_eq_zero] at this
    exact this
  simp [hα, hβ, hκ]

/-- **The product chart from a meridian**. -/
theorem isChart_of_meridian (H : ChartHyp o e S W f) (hγ : IsMeridian o e S γ L a) :
    ∃ (χ : ℝ × ℝ × ℝ → E3) (ε : ℝ), IsChart o e S W f χ L ε := by
  obtain ⟨N, Fl, ε₁, ε, F⟩ := H.exists_chartFlow
  have hmem : ∀ u : ℝ × ℝ × ℝ, u.1 ∈ Icc (-ε) ε → chartMap o e Fl γ u ∈ W := fun u hu =>
    H.stable _ (F.mem_W (F.mem_Ioo hu) (F.sub (hγ.mem _))) _
  have hval : ∀ u : ℝ × ℝ × ℝ, u.1 ∈ Icc (-ε) ε → f (chartMap o e Fl γ u) = u.1 := by
    intro u hu
    rw [chartMap_apply, H.f_inv, F.first H (F.sub (hγ.mem _)) (F.mem_Ioo hu),
      H.zero _ (hγ.mem _), zero_add]
  refine ⟨chartMap o e Fl γ, ε, ⟨F.pos, hγ.length, fun u hu => ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- chart
    obtain ⟨ψ, m, φ⟩ := u
    have hi := injective_fderiv_chartMap H F hγ (m := m) (φ := φ) hu
    refine ⟨contDiffAt_chartMap H F hγ hu, ⟨hi, ?_⟩, hmem _ hu, hval _ hu,
      gradient_ne_zero_of_fderiv (H.reg _ (hmem _ hu))⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank finrank_prod3
      (f := (fderiv ℝ (chartMap o e Fl γ) (ψ, m, φ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] E3))).1 hi
  · -- fibers
    rintro ⟨ψ, m, φ⟩ ⟨ψ', m', φ'⟩ hu hv
    have hψ := F.mem_Ioo hu
    constructor
    · intro h
      have hψψ : ψ = ψ' := by
        have h1 := hval _ hu
        have h2 := hval _ hv
        simp only at h1 h2
        rw [← h1, ← h2, h]
      subst hψψ
      refine ⟨rfl, (hγ.fibers m m' φ φ').1 ?_⟩
      rw [chartMap_apply, chartMap_apply] at h
      simp only at h
      rw [F.equiv H (hγ.mem m) φ hψ, F.equiv H (hγ.mem m') φ' hψ] at h
      have e1 := F.inv H (H.inv _ (hγ.mem m) φ) hu
      have e2 := F.inv H (H.inv _ (hγ.mem m') φ') hu
      rw [h] at e1
      exact e1.symm.trans e2
    · rintro ⟨hψψ, hi, hk⟩
      simp only at hψψ
      subst hψψ
      have h := (hγ.fibers m m' φ φ').2 ⟨hi, hk⟩
      rw [chartMap_apply, chartMap_apply]
      simp only
      rw [F.equiv H (hγ.mem m) φ hψ, F.equiv H (hγ.mem m') φ' hψ, h]
  · -- central
    apply Subset.antisymm
    · rintro _ ⟨⟨r, m, φ⟩, ⟨hr, -⟩, rfl⟩
      have hr0 : r = 0 := le_antisymm hr.2 hr.1
      subst hr0
      rw [chartMap_zero F hγ]
      exact H.inv _ (hγ.mem m) φ
    · intro x hx
      obtain ⟨m, φ, rfl⟩ := hγ.cover x hx
      exact ⟨(0, m, φ), ⟨⟨le_rfl, le_rfl⟩, mem_univ _⟩, chartMap_zero F hγ m φ⟩
  · -- meridian
    refine ⟨a, hγ.unit, hγ.perp, fun m => ?_⟩
    have hfun : (fun z => chartMap o e Fl γ (0, z, 0)) = γ := funext fun z => by
      rw [chartMap_zero F hγ, rotatePoint_zero]
    rw [hfun]
    refine ⟨hγ.speed m, ?_⟩
    obtain ⟨r, z, hr, hrz⟩ := hγ.plane m
    exact ⟨r, z, hr, by rw [chartMap_zero F hγ, rotatePoint_zero, hrz]⟩
  · -- rotation
    intro r _ m φ
    rw [chartMap_apply, chartMap_apply]
    simp only [rotatePoint_zero]
  · -- flow
    rintro ⟨ψ, m, φ⟩ hu
    exact fderiv_chartMap_one H F hγ hu

end Chart

end QS.FlatFrontierChart

end
