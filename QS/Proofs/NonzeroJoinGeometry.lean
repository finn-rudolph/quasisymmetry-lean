module

public import QS.Defs.AngularAction
public import QS.Defs.RotationMatch
public import QS.Statements.MagneticTimeAnalytic
public import QS.Proofs.PropagateFlow
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Compactness.Compact

/-! Geometric and transport lemmas for `NonzeroPairingJoin` (`statements/NonzeroPairingJoin.md`),
none of which uses variation of the strength.

* `label_image_mem_nhds`: a regular label maps neighbourhoods to neighbourhoods.
* `rotationField_eq_of_eqOn`: two affine rotation fields agreeing on an open set are equal.
* `orbit_patch`: local proportionality `K - R = f K` near a whole `K` orbit on which `K = R`
  gives an open saturated patch on which the action is the rotation (divergence and least
  periods).
* `flow_eq_rotatePoint_along`: along a magnetic trajectory meeting such a patch, the action is
  the rotation, by `MagneticTimeAnalytic` applied to `Φ_w ∘ γ` and `ρ_w ∘ γ`. Only the
  trajectory clause of `MagneticTimeAnalytic` is used. -/

public section

namespace QS

namespace NonzeroJoin

open Filter Topology Set
open scoped ContDiff

/-- An equilibrium is scalar MHD in the sense of `MagneticTimeAnalytic`. -/
theorem scalarMHD_of_equilibrium {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}
    (h : IsEquilibrium U B p) : IsScalarMHD U B p :=
  ⟨h.isOpen, h.field_smooth, h.pressure_smooth, h.solenoidal, h.balance⟩

/-- A regular label is open at each point: it maps neighbourhoods to neighbourhoods. -/
theorem label_image_mem_nhds {V : Set E3} {s : E3 → ℝ} (hV : IsOpen V)
    (hs : ContDiffOn ℝ ∞ s V) (hreg : ∀ x ∈ V, gradient s x ≠ 0) {x : E3} (hx : x ∈ V)
    {U : Set E3} (hU : U ∈ 𝓝 x) : s '' U ∈ 𝓝 (s x) := by
  have hsx : ContDiffAt ℝ ∞ s x := hs.contDiffAt (hV.mem_nhds hx)
  have hstrict : HasStrictFDerivAt s (fderiv ℝ s x) x :=
    hsx.hasStrictFDerivAt (hsx.differentiableAt (by simp)).hasFDerivAt (by simp)
  have hne : fderiv ℝ s x ≠ 0 := fderiv_ne_zero_of_gradient_ne_zero (hreg x hx)
  obtain ⟨w, hw⟩ : ∃ w, fderiv ℝ s x w ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (ContinuousLinearMap.ext h)
  have hrange : (fderiv ℝ s x).range = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun r => ⟨(r / fderiv ℝ s x w) • w, ?_⟩
    simp only [ContinuousLinearMap.coe_coe, map_smul, smul_eq_mul]
    field_simp
  rw [← hstrict.map_nhds_eq_of_surj hrange]
  exact image_mem_map hU

/-- Each slice of the action is smooth on the domain. -/
theorem contDiffOn_flow_slice {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) (w : ℝ) : ContDiffOn ℝ ∞ (Φ w) V := by
  have h := act.smooth.comp (contDiffOn_const.prodMk contDiffOn_id)
    (fun x hx => ⟨mem_univ _, hx⟩ : MapsTo (fun x : E3 => (w, x)) V (univ ×ˢ V))
  exact h

/-- If the action is the rotation at a point of the domain, so is its generator. -/
theorem generator_eq_of_flow {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {o e : E3} (he : ‖e‖ = 1) {x : E3} (hx : x ∈ V)
    (h : ∀ w, Φ w x = rotatePoint o e w x) : K x = rotationField o e x := by
  have h1 := act.velocity x hx 0
  rw [act.zero x hx] at h1
  have h2 := hasDerivAt_rotatePoint (o := o) he x 0
  rw [rotatePoint_zero] at h2
  have hfun : (fun w => Φ w x) = fun w => rotatePoint o e w x := funext h
  rw [hfun] at h1
  exact h1.unique h2

/-- Two affine rotation fields agreeing on a nonempty open set agree everywhere. -/
theorem rotationField_eq_of_eqOn {o e o' e' : E3} {U : Set E3} (hU : IsOpen U) {x₁ : E3}
    (hx₁ : x₁ ∈ U) (h : EqOn (rotationField o e) (rotationField o' e') U) (y : E3) :
    rotationField o e y = rotationField o' e' y := by
  set L : E3 →L[ℝ] E3 := crossLeftCLM e - crossLeftCLM e'
  set c : E3 := rotationField o e x₁ - rotationField o' e' x₁
  have hD : ∀ x, rotationField o e x - rotationField o' e' x = L (x - x₁) + c := by
    intro x
    simp only [L, c, rotationField_eq_crossLeftCLM, sub_apply]
    rw [← sub_add_sub_cancel x x₁ o, ← sub_add_sub_cancel x x₁ o', map_add, map_add]
    abel
  have hfun : (fun x => rotationField o e x - rotationField o' e' x) = fun x => L (x - x₁) + c :=
    funext hD
  have hderiv : HasFDerivAt (fun x => rotationField o e x - rotationField o' e' x) L x₁ := by
    rw [hfun]
    have := (L.hasFDerivAt.comp x₁ ((hasFDerivAt_id x₁).sub_const x₁)).add_const c
    simpa using this
  have hev : (fun x => rotationField o e x - rotationField o' e' x) =ᶠ[𝓝 x₁] fun _ => 0 := by
    filter_upwards [hU.mem_nhds hx₁] with x hx
    rw [h hx, sub_self]
  have hL : L = 0 := (hderiv.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_const 0 x₁)
  have := hD y
  rw [hL, zero_apply, zero_add] at this
  have hc : c = 0 := by simp only [c, h hx₁, sub_self]
  rw [hc] at this
  exact sub_eq_zero.mp this

/-- The derivative of the rotation field is the cross product with its axis. -/
theorem hasFDerivAt_rotationField (o e x : E3) :
    HasFDerivAt (rotationField o e) (crossLeftCLM e) x := by
  have h : rotationField o e = fun y => crossLeftCLM e (y - o) :=
    funext (rotationField_eq_crossLeftCLM o e)
  rw [h]
  have := (crossLeftCLM e).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const o)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

/-- The rotation field is divergence free. -/
theorem divergence_rotationField (o e x : E3) : divergence (rotationField o e) x = 0 := by
  have hd : fderiv ℝ (rotationField o e) x = crossLeftCLM e := (hasFDerivAt_rotationField o e x).fderiv
  simp only [divergence_eq_sum3, partialDeriv, hd, crossLeftCLM_apply, cross_apply_zero,
    cross_apply_one, cross_apply_two]
  simp

/-- The divergence of a difference. -/
theorem divergence_sub {X Y : E3 → E3} {x : E3} (hX : DifferentiableAt ℝ X x)
    (hY : DifferentiableAt ℝ Y x) :
    divergence (fun y => X y - Y y) x = divergence X x - divergence Y x := by
  simp only [divergence, partialDeriv]
  rw [fderiv_fun_sub hX hY]
  simp [Finset.sum_sub_distrib]

/-- The full rotation is the identity. -/
theorem rotatePoint_two_pi (o e x : E3) : rotatePoint o e (2 * Real.pi) x = x := by
  simp [rotatePoint, rotateVector, Real.cos_two_pi, Real.sin_two_pi]

/-- On a free circle action of period `2π`, a set containing the orbit points for times in
`[0, 2π]` contains the whole orbit. -/
theorem flow_mem_of_Icc {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {x : E3} (hx : x ∈ V) {N : Set E3}
    (h : ∀ w ∈ Icc (0 : ℝ) (2 * Real.pi), Φ w x ∈ N) (w : ℝ) : Φ w x ∈ N := by
  have hpi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊w / (2 * Real.pi)⌋ with hk
  set r := w - (k : ℝ) * (2 * Real.pi) with hr
  have hr0 : 0 ≤ r := by
    have := (le_div_iff₀ hpi).mp (Int.floor_le (w / (2 * Real.pi)))
    linarith
  have hr1 : r ≤ 2 * Real.pi := by
    have := (div_lt_iff₀ hpi).mp (Int.lt_floor_add_one (w / (2 * Real.pi)))
    linarith
  have hkx : Φ ((k : ℝ) * (2 * Real.pi)) x = x := (act.free x hx _).2 ⟨k, by ring⟩
  have hsplit : Φ w x = Φ r (Φ ((k : ℝ) * (2 * Real.pi)) x) := by
    rw [← act.add x hx]
    congr 1
    rw [hr]
    ring
  rw [hsplit, hkx]
  exact h r ⟨hr0, hr1⟩

/-- The points whose orbit stays in an open set form an open set. -/
theorem isOpen_orbit_subset {V : Set E3} (hV : IsOpen V) {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {N : Set E3} (hN : IsOpen N) :
    IsOpen {x | x ∈ V ∧ ∀ w ∈ Icc (0 : ℝ) (2 * Real.pi), Φ w x ∈ N} := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxN⟩
  have hcont : ∀ w : ℝ, ContinuousAt (fun z : E3 × ℝ => Φ z.2 z.1) (x, w) := by
    intro w
    have h1 : ContinuousAt (Function.uncurry Φ) (w, x) :=
      act.smooth.continuousOn.continuousAt ((isOpen_univ.prod hV).mem_nhds ⟨mem_univ _, hx⟩)
    exact (ContinuousAt.comp (x := (x, w)) (f := Prod.swap) h1 continuous_swap.continuousAt :)
  have hev : ∀ᶠ z in 𝓝 x, ∀ w ∈ Icc (0 : ℝ) (2 * Real.pi), Φ w z ∈ N :=
    isCompact_Icc.eventually_forall_of_forall_eventually fun w hw =>
      (hcont w).preimage_mem_nhds (hN.mem_nhds (hxN w hw))
  filter_upwards [hev, hV.mem_nhds hx] with z hz hzV
  exact ⟨hzV, hz⟩

/-- A whole `K` orbit on which `R = c K` with `1/2 < c < 3/2` has `c = 1`, and the action is
the rotation on it: the orbits of `K` and of `R` both have least period `2π`. -/
theorem flow_eq_rotatePoint_of_multiple {V : Set E3} {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K) {o e : E3} (he : ‖e‖ = 1) {x : E3} (hx : x ∈ V) {c : ℝ}
    (hc1 : 1 / 2 < c) (hc2 : c < 3 / 2)
    (hmul : ∀ w : ℝ, rotationField o e (Φ w x) = c • K (Φ w x)) :
    ∀ w : ℝ, Φ w x = rotatePoint o e w x := by
  -- the rescaled orbit solves the equation of the rotation field
  have hscaled : (fun w => Φ (c * w) x) = fun w => rotatePoint o e w x := by
    have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
      (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ (c * w) x)
      (g := fun w => rotatePoint o e w x)
      (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
      (fun t => ⟨by
        have h1 := (act.velocity x hx (c * t)).scomp t ((hasDerivAt_id t).const_mul c)
        have h2 : (c * 1) • K (Φ (c * t) x) = rotationField o e (Φ (c * t) x) := by
          rw [hmul, mul_one]
        rw [h2] at h1
        exact h1, trivial⟩)
      (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
      (by simp only [mul_zero, act.zero x hx, rotatePoint_zero])
    exact this
  have h2pi : Φ (c * (2 * Real.pi)) x = x := by
    have := congrFun hscaled (2 * Real.pi)
    rw [this, rotatePoint_two_pi]
  obtain ⟨k, hk⟩ := (act.free x hx _).1 h2pi
  have hpi : 0 < 2 * Real.pi := by positivity
  have hck : c = k := by
    have : (c - k) * (2 * Real.pi) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · linarith
  have hk1 : k = 1 := by
    have h1 : (1 / 2 : ℝ) < k := hck ▸ hc1
    have h2 : (k : ℝ) < 3 / 2 := hck ▸ hc2
    have h1' : (0 : ℝ) < k := by linarith
    have h2' : (k : ℝ) < 2 := by linarith
    have : (0 : ℤ) < k := by exact_mod_cast h1'
    have : k < (2 : ℤ) := by exact_mod_cast h2'
    omega
  have hc : c = 1 := by rw [hck, hk1]; simp
  intro w
  have := congrFun hscaled w
  simp only [hc, one_mul] at this
  exact this

/-- **Orbit patch.** Suppose `K = R` on a whole orbit of the action, `⟪B, K⟫ ≠ 0` there, and
near every point of the orbit `K - R` is proportional to `K` in the form given by the local
Cauchy assertion. Then there is an open saturated set containing the orbit on which the action
is the rotation `rotatePoint o e`. Divergence makes the factor constant on orbits; the least
period `2π` of both flows and continuity of the factor give zero. -/
theorem orbit_patch {V : Set E3} (hV : IsOpen V) {Φ : ℝ → E3 → E3} {K B : E3 → E3}
    (act : IsFreeCircleAction V Φ K) (hdivK : ∀ x ∈ V, divergence K x = 0)
    (hB : ContDiffOn ℝ ∞ B V) {o e : E3} (he : ‖e‖ = 1) {x₀ : E3} (hx₀ : x₀ ∈ V)
    (hpair : ∀ w : ℝ, inner ℝ (B (Φ w x₀)) (K (Φ w x₀)) ≠ 0)
    (hzero : ∀ w : ℝ, K (Φ w x₀) = rotationField o e (Φ w x₀))
    (hprop : ∀ w : ℝ, ∀ᶠ x in 𝓝 (Φ w x₀),
      inner ℝ (B x) (K x) • (K x - rotationField o e x) =
        inner ℝ (B x) (K x - rotationField o e x) • K x) :
    ∃ P : Set E3, IsOpen P ∧ P ⊆ V ∧ x₀ ∈ P ∧
      ∀ x ∈ P, ∀ w : ℝ, Φ w x ∈ P ∧ Φ w x = rotatePoint o e w x := by
  set R := rotationField o e with hRdef
  set g : E3 → ℝ := fun x => inner ℝ (B x) (K x) with hg
  set f : E3 → ℝ := fun x => inner ℝ (B x) (K x - R x) / g x with hf
  set W : Set E3 := {x | ∀ᶠ y in 𝓝 x, g y • (K y - R y) = inner ℝ (B y) (K y - R y) • K y}
    with hWdef
  have hW : IsOpen W := isOpen_setOfPred_eventually_nhds
  set N : Set E3 := {x | x ∈ V ∧ x ∈ W ∧ g x ≠ 0 ∧ |f x| < 1 / 2} with hNdef
  have hBd : ∀ x ∈ V, DifferentiableAt ℝ B x := fun x hx =>
    (hB.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hKd : ∀ x ∈ V, DifferentiableAt ℝ K x := fun x hx =>
    (act.generator_smooth.differentiableOn (by simp)).differentiableAt (hV.mem_nhds hx)
  have hRd : Differentiable ℝ R := (contDiff_rotationField o e).differentiable (by simp)
  have hgc : ∀ x ∈ V, ContinuousAt g x := fun x hx =>
    (hBd x hx).continuousAt.inner (hKd x hx).continuousAt
  have hfc : ∀ x ∈ V, g x ≠ 0 → ContinuousAt f x := fun x hx hgx =>
    ((hBd x hx).continuousAt.inner ((hKd x hx).continuousAt.sub (hRd x).continuousAt)).div
      (hgc x hx) hgx
  have hfd : ∀ x ∈ V, g x ≠ 0 → DifferentiableAt ℝ f x := fun x hx hgx => by
    have h1 := ((hBd x hx).inner ℝ ((hKd x hx).fun_sub (hRd x))).fun_mul
      (((hBd x hx).inner ℝ (hKd x hx)).fun_inv hgx)
    simpa only [hf, div_eq_mul_inv] using h1
  have hN : IsOpen N := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hx, hxW, hgx, hfx⟩
    filter_upwards [hV.mem_nhds hx, hW.mem_nhds hxW, (hgc x hx).eventually_ne hgx,
      (hfc x hx hgx).abs.preimage_mem_nhds (Iio_mem_nhds hfx)] with y hy hyW hyg hyf
    exact ⟨hy, hyW, hyg, hyf⟩
  -- on `N`, `K - R = f K` near each point
  have hloc : ∀ y ∈ N, ∀ᶠ z in 𝓝 y, K z - R z = f z • K z := by
    rintro y ⟨hy, hyW, hgy, -⟩
    filter_upwards [hyW, (hgc y hy).eventually_ne hgy] with z hz hgz
    show K z - R z = (inner ℝ (B z) (K z - R z) / g z) • K z
    rw [div_eq_inv_mul, mul_smul, ← hz, smul_smul, inv_mul_cancel₀ hgz, one_smul]
  -- divergence: the factor is constant along `K`
  have hKf : ∀ y ∈ N, fderiv ℝ f y (K y) = 0 := by
    intro y hyN
    have hy := hyN.1
    have hgy := hyN.2.2.1
    have h1 := divergence_congr (hloc y hyN)
    rw [divergence_sub (hKd y hy) (hRd y), divergence_smul (hfd y hy hgy) (hKd y hy),
      hdivK y hy, divergence_rotationField] at h1
    linarith
  -- the orbit of `x₀` lies in `N`
  have horbit : ∀ w : ℝ, Φ w x₀ ∈ N := by
    intro w
    have hmem : Φ w x₀ ∈ V := (act.image_eq w) ▸ mem_image_of_mem _ hx₀
    refine ⟨hmem, hprop w, hpair w, ?_⟩
    simp only [hf, hzero w, sub_self, inner_zero_right, zero_div, abs_zero]
    norm_num
  set P : Set E3 := {x | x ∈ V ∧ ∀ w ∈ Icc (0 : ℝ) (2 * Real.pi), Φ w x ∈ N} with hPdef
  have hP : IsOpen P := isOpen_orbit_subset hV act hN
  have hall : ∀ x ∈ P, ∀ w : ℝ, Φ w x ∈ N := fun x hx w => flow_mem_of_Icc act hx.1 hx.2 w
  refine ⟨P, hP, fun x hx => hx.1, ⟨hx₀, fun w _ => horbit w⟩, ?_⟩
  intro x hxP w
  have hx : x ∈ V := hxP.1
  have hmemP : ∀ w : ℝ, Φ w x ∈ P := by
    intro w
    refine ⟨(act.image_eq w) ▸ mem_image_of_mem _ hx, fun w' _ => ?_⟩
    rw [← act.add x hx]
    exact hall x hxP _
  refine ⟨hmemP w, ?_⟩
  -- constancy of the factor along the orbit
  have hconst : ∀ w : ℝ, f (Φ w x) = f x := by
    have hderiv : ∀ t : ℝ, HasDerivAt (fun t => f (Φ t x)) 0 t := by
      intro t
      obtain ⟨hyV, -, hgy, -⟩ := hall x hxP t
      have := (hfd _ hyV hgy).hasFDerivAt.comp_hasDerivAt t (act.velocity x hx t)
      rwa [hKf _ (hall x hxP t)] at this
    intro w
    have := is_const_of_deriv_eq_zero (f := fun t => f (Φ t x))
      (fun t => (hderiv t).differentiableAt) (fun t => (hderiv t).deriv) w 0
    simpa [act.zero x hx] using this
  set c₀ := f x
  have hc₀ : |c₀| < 1 / 2 := (hall x hxP 0 |> fun h => by
    rw [act.zero x hx] at h; exact h.2.2.2)
  have hmul : ∀ w : ℝ, R (Φ w x) = (1 - c₀) • K (Φ w x) := by
    intro w
    have h1 := (hloc _ (hall x hxP w)).self_of_nhds
    rw [hconst w] at h1
    rw [sub_smul, one_smul, ← h1]
    abel
  have hlo : 1 / 2 < 1 - c₀ := by
    have := (abs_lt.mp hc₀).2
    linarith
  have hhi : 1 - c₀ < 3 / 2 := by
    have := (abs_lt.mp hc₀).1
    linarith
  exact flow_eq_rotatePoint_of_multiple act he hx hlo hhi hmul w

/-- **Line propagation.** If the action is the rotation on an open set `P` and a magnetic
trajectory meets `P`, the action is the rotation at every point of the trajectory: for each
angle `w`, `Φ_w ∘ γ` is a magnetic trajectory, hence analytic by `MagneticTimeAnalytic`,
`ρ_w ∘ γ` is an affine image of an analytic curve, and the two agree near the meeting time. -/
theorem flow_eq_rotatePoint_along (hT : MagneticTimeAnalytic) {V : Set E3} {B : E3 → E3}
    {p : E3 → ℝ} (mhd : IsScalarMHD V B p) {Φ : ℝ → E3 → E3} {K : E3 → E3}
    (act : IsFreeCircleAction V Φ K)
    (hfield : ∀ x ∈ V, ∀ v : ℝ, fderiv ℝ (Φ v) x (B x) = B (Φ v x))
    {o e : E3} {P : Set E3} (hP : IsOpen P)
    (hrot : ∀ x ∈ P, ∀ w : ℝ, Φ w x = rotatePoint o e w x)
    {J : Set ℝ} {γ : ℝ → E3} (hγ : IsMagneticTrajectory V B J γ) {τ₁ : ℝ} (hτ₁ : τ₁ ∈ J)
    (hP₁ : γ τ₁ ∈ P) (w : ℝ) :
    ∀ τ ∈ J, Φ w (γ τ) = rotatePoint o e w (γ τ) := by
  have hderiv : ∀ τ ∈ J, HasDerivAt γ (B (γ τ)) τ := fun τ hτ =>
    (hγ.velocity τ hτ).hasDerivAt (hγ.isOpen.mem_nhds hτ)
  have hflow : ∀ τ ∈ J, HasDerivAt (fun τ => Φ w (γ τ)) (B (Φ w (γ τ))) τ := by
    intro τ hτ
    have hx : γ τ ∈ V := hγ.interior hτ
    have hd : DifferentiableAt ℝ (Φ w) (γ τ) :=
      ((contDiffOn_flow_slice act w).differentiableOn (by simp)).differentiableAt
        (mhd.isOpen.mem_nhds hx)
    have := hd.hasFDerivAt.comp_hasDerivAt τ (hderiv τ hτ)
    rwa [hfield _ hx] at this
  have htraj : IsMagneticTrajectory V B J (fun τ => Φ w (γ τ)) :=
    { isOpen := hγ.isOpen
      interval := hγ.interval
      nonempty := hγ.nonempty
      interior := fun τ hτ => (act.image_eq w) ▸ mem_image_of_mem _ (hγ.interior hτ)
      velocity := fun τ hτ => (hflow τ hτ).hasDerivWithinAt }
  have han1 := (hT V B p mhd).1 J _ htraj
  have hanγ := (hT V B p mhd).1 J γ hγ
  have han2 : AnalyticOnNhd ℝ (fun τ => rotatePoint o e w (γ τ)) J := by
    intro τ hτ
    simp only [rotatePoint_eq_rotateCLM]
    exact analyticAt_const.add
      (((rotateCLM e w).analyticAt _).comp ((hanγ τ hτ).sub analyticAt_const))
  have hev : (fun τ => Φ w (γ τ)) =ᶠ[𝓝 τ₁] fun τ => rotatePoint o e w (γ τ) := by
    filter_upwards [(hderiv τ₁ hτ₁).continuousAt.preimage_mem_nhds (hP.mem_nhds hP₁)] with τ hτ
    exact hrot _ hτ w
  exact han1.eqOn_of_preconnected_of_eventuallyEq han2 hγ.interval.isPreconnected hτ₁ hev

end NonzeroJoin

end QS
