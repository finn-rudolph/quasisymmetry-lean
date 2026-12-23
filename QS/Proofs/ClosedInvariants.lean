module

public import QS.Proofs.ClosedBand
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Invariants (step C1.6)

From here on `Y(F) ≠ 0` somewhere on each surface of the interval `D`. On
such a surface the direction of symmetry `K` is not parallel to `Y`, and it
annihilates all `c_n` (step C1.4). So an analytic function is an invariant,
that is constant on these surfaces, as soon as its differential vanishes
on every vector on which the `dc_n` look like a common infinitesimal phase
shift `dc_n = n a c_n`. Examples are `c_0`, `|c_n|²` and
`c_l^n · conj(c_n)^l` for `l, n ≥ 1`. The period `T` is an invariant by
step C1.4. Invariants are constant on field lines, and the
gradients of two invariants are parallel on the solid, by analyticity.

A point is critical if the differentials of all invariants vanish there.
At a critical point `dp = 0`. If moreover all `dc_n` vanish, `n > 0`, then
`dF = 0`.
-/

@[expose] public section

namespace QS.Analytic

open Set Filter Topology JointBoozer OpenLine UnitFourier Complex
open scoped ContDiff ComplexConjugate

variable {U Γ : Set E3} {B : E3 → E3} {p s T : E3 → ℝ} {D : Set ℝ}
    {φ : ℝ × E3 → E3} {x : E3}

/-- The standing assumptions of steps C1.6 to C6: all lines are closed with
period function `T`, and the field is quasisymmetric with `Y(F) ≠ 0`
somewhere on each surface of the interval `D`. -/
structure WaveBand (U Γ : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (D : Set ℝ)
    (φ : ℝ × E3 → E3) (T : E3 → ℝ) : Prop where
  eq : IsNestedEquilibrium U Γ B p s
  an : AnalyticOnNhd ℝ B U
  closed : ∀ x ∈ U, OnClosedLine U B x
  band : IsBandInterval (s '' (U \ Γ)) D
  qs : ∀ t ∈ D, IsQuasisymmetricOn (leaf (U \ Γ) s t) B s
  varying : ∀ t ∈ D, ∃ x ∈ leaf (U \ Γ) s t, slope B s (1,0) x ≠ 0
  per : Period B U φ T

/-- A complex invariant: analytic on the solid and constant on each surface of the interval. -/
def ComplexInv (U Γ : Set E3) (s : E3 → ℝ) (D : Set ℝ) (f : E3 → ℂ) : Prop :=
  AnalyticOnNhd ℝ f U ∧ ∀ t ∈ D, ∀ x ∈ leaf (U \ Γ) s t, ∀ y ∈ leaf (U \ Γ) s t, f x = f y

/-- A critical point: the differential of every invariant vanishes there. -/
def Critical (U Γ : Set E3) (s : E3 → ℝ) (D : Set ℝ) (x : E3) : Prop :=
  ∀ f, Inv U Γ s D f → fderiv ℝ f x = 0

/-- The differential of a complex invariant vanishes at a critical point. -/
theorem ComplexInv.critical {f : E3 → ℂ} (hi : ComplexInv U Γ s D f)
    (hx : x ∈ U) (hc : Critical U Γ s D x) : fderiv ℝ f x = 0 := by
  have he (L : ℂ →L[ℝ] ℝ) (v : E3) : L (fderiv ℝ f x v) = 0 := by
    have hz := hc (L ∘ f) ⟨fun z hz => (L.analyticAt _).comp (hi.1 z hz),
      fun t ht y hy z hz => congrArg L (hi.2 t ht y hy z hz)⟩
    rw [fderiv_comp _ L.differentiableAt (hi.1 x hx).differentiableAt, L.fderiv] at hz
    exact DFunLike.congr_fun hz v
  exact ContinuousLinearMap.ext fun v => Complex.ext (he reCLM v) (he imCLM v)

/-- A frame field is a combination of `Y` and the transverse frame field. -/
theorem frame_split (B : E3 → E3) (s : E3 → ℝ) (x : E3) (b c : ℝ) :
    frameField B s b c x = b • Y B x + c • frameField B s 0 1 x := by
  simp only [frameField, Y, F, zero_smul, one_smul, zero_add, smul_add]
  rw [smul_comm b, smul_comm c]

namespace WaveBand

variable (w : WaveBand U Γ B p s D φ T)

include w

/-- Each surface of the interval has Boozer angles. -/
theorem chart {t : ℝ} (ht : t ∈ D) :
    ∃ X, IsJointChart (leaf (U \ Γ) s t) B s X := by
  obtain ⟨X,_,_,_,hX,-⟩ := w.qs _ ht
  exact ⟨X,hX⟩

/-- On each surface of the interval a frame field with nonzero transverse
part annihilates all `c_n`. -/
theorem null_dir {t : ℝ} (ht : t ∈ D) :
    ∃ v : ℝ × ℝ, v.2 ≠ 0 ∧ ∀ n : ℤ, ∀ z ∈ leaf (U \ Γ) s t,
      fderiv ℝ (mode B φ T n) z (frameField B s v.1 v.2 z) = 0 := by
  obtain ⟨X,hX⟩ := w.chart ht
  obtain ⟨v,hv,he⟩ := (quasisymmetricOn_iff_slope (frameHyp w.eq) hX).mp (w.qs t ht)
  refine ⟨v,?_,w.per.kill_chart w.eq w.an sdiff_subset (frameHyp w.eq) hX v he⟩
  intro h0
  obtain ⟨z,hz,hn⟩ := w.varying t ht
  have h1 := he z hz
  rw [← Prod.mk.eta (p := v), slope_linear, h0, zero_mul, add_zero] at h1
  exact hv (Prod.ext ((mul_eq_zero.mp h1).resolve_right hn) h0)

/-- The period is an invariant. -/
theorem period : Inv U Γ s D T := by
  refine ⟨w.per.analytic, fun t ht => ?_⟩
  obtain ⟨X,hX⟩ := w.chart ht
  exact w.per.constant_leaf w.eq w.an sdiff_subset (frameHyp w.eq) hX

/-- On a surface of the interval the gradient of an invariant is normal to the surface. -/
theorem tangent_leaf {f : E3 → ℝ} (hi : Inv U Γ s D f) {t : ℝ} (ht : t ∈ D)
    (hx : x ∈ leaf (U \ Γ) s t) {v : E3} (hv : inner ℝ (gradient s x) v = 0) :
    inner ℝ (gradient f x) v = 0 := by
  obtain ⟨X,hX⟩ := w.chart ht
  rw [← fderiv_eq_inner_gradient, eq_frameField (w.eq.nonzero x hx.1.1)
    (w.eq.label.tangent _ hx.1) (w.eq.label.regular _ hx.1) hv]
  exact leaf_zero (frameHyp w.eq) hX (fun z hz => (hi.1 z hz.1.1).differentiableAt)
    (hi.2 _ ht) _ _ _ hx

/-- Step C1.6 (a). Invariants are constant on field lines. -/
theorem tangent {f : E3 → ℝ} (hi : Inv U Γ s D f) (hx : x ∈ U) :
    inner ℝ (B x) (gradient f x) = 0 := by
  refine analytic_band w.eq w.band (f := fun z => inner ℝ (B z) (gradient f z))
    (g := fun _ => 0) (fun z hz => ?_) (fun _ _ => analyticAt_const) ?_ hx
  · exact ((w.an z hz).contDiffAt.inner ℝ (contDiffAt_gradient (hi.1 z hz).contDiffAt)).analyticAt
  · intro t ht z hz
    dsimp only
    rw [real_inner_comm]
    exact w.tangent_leaf hi ht hz ((real_inner_comm _ _).trans (w.eq.label.tangent _ hz.1))

/-- Step C1.6 (b). The gradients of two invariants are parallel on the solid. -/
theorem parallel {f g : E3 → ℝ} (hi : Inv U Γ s D f) (hj : Inv U Γ s D g) (hx : x ∈ U) :
    cross (gradient f x) (gradient g x) = 0 := by
  refine analytic_band w.eq w.band (f := fun z => cross (gradient f z) (gradient g z))
    (g := fun _ => 0) (fun z hz => ?_) (fun _ _ => analyticAt_const) ?_ hx
  · exact (contDiffAt_cross (contDiffAt_gradient (hi.1 z hz).contDiffAt)
      (contDiffAt_gradient (hj.1 z hz).contDiffAt)).analyticAt
  · intro t ht z hz
    dsimp only
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_cross_eq]
    apply w.tangent_leaf hi ht hz
    rw [real_inner_comm, inner_cross_eq]
    apply w.tangent_leaf hj ht hz
    rw [real_inner_comm, inner_cross_self_right]

/-- An analytic function is an invariant if its differential vanishes on
every vector on which the differentials of the `c_n` are a common
infinitesimal phase shift, `dc_n(v) = n a c_n`. -/
theorem invariant {f : E3 → ℂ} (hf : AnalyticOnNhd ℝ f U)
    (he : ∀ z ∈ U, ∀ (v : E3) (a : ℂ),
      (∀ n : ℤ, fderiv ℝ (mode B φ T n) z v = (n : ℂ) * a * mode B φ T n z) →
      fderiv ℝ f z v = 0) : ComplexInv U Γ s D f := by
  refine ⟨hf,fun t ht => ?_⟩
  obtain ⟨X,hX⟩ := w.chart ht
  obtain ⟨k,hk,hc⟩ := w.null_dir ht
  apply leaf_const (frameHyp w.eq) hX (fun z hz => (hf _ hz.1.1).differentiableAt)
  intro z hz b c
  have hy : fderiv ℝ f z (Y B z) = 0 := by
    apply he z hz.1.1 _ (2 * Real.pi * Complex.I / T z)
    intro n
    rw [w.per.along_Y w.eq w.an _ hz.1.1, freq]
    ring
  have hv := he z hz.1.1 (frameField B s k.1 k.2 z) 0 (fun n => by simp [hc n z hz])
  rw [frame_split, map_add, map_smul, hy, smul_zero, zero_add, map_smul] at hv
  have hu := (smul_eq_zero.mp hv).resolve_left hk
  rw [frame_split, map_add, map_smul, hy, map_smul, hu, smul_zero, smul_zero, add_zero]

/-- The mean `c_0` is an invariant. -/
theorem zero_mode : ComplexInv U Γ s D (mode B φ T 0) :=
  w.invariant (w.per.mode_analytic w.an 0) fun _ _ _ _ hd => by simp [hd 0]

/-- `c_n c_{-n}` is an invariant. -/
theorem product (n : ℤ) :
    ComplexInv U Γ s D (fun z => mode B φ T n z * mode B φ T (-n) z) := by
  have h1 := w.per.mode_analytic w.an n
  have h2 := w.per.mode_analytic w.an (-n)
  apply w.invariant (f := fun z => mode B φ T n z * mode B φ T (-n) z) (fun z hz => (h1 z hz).mul (h2 z hz))
  intro z hz v a hd
  rw [fderiv_fun_mul (h1 z hz).differentiableAt (h2 z hz).differentiableAt,
    add_apply, smul_apply, smul_apply, hd, hd, smul_eq_mul, smul_eq_mul, Int.cast_neg]
  ring

/-- Step C1.6 (c). `|c_n|²` is an invariant. -/
theorem weight (n : ℤ) : Inv U Γ s D (fun z => ‖mode B φ T n z‖ ^ 2) := by
  refine ⟨fun z hz => (((w.per.mode_analytic w.an n z hz).contDiffAt (n := ω)).norm_sq ℝ).analyticAt,
    fun t ht z hz y hy => ?_⟩
  have he := (w.product n).2 t ht z hz y hy
  dsimp only at he
  rw [mode_neg, mode_neg, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq] at he
  exact ofReal_injective he

/-- Step C1.6 (c). `c_l^n · c_{-n}^l` is an invariant for `l, n ≥ 1`. -/
theorem mixed (l n : ℤ) (hl : 0 < l) (hn : 0 < n) :
    ComplexInv U Γ s D (fun z => mode B φ T l z ^ n.toNat * mode B φ T (-n) z ^ l.toNat) := by
  have h1 := w.per.mode_analytic w.an l
  have h2 := w.per.mode_analytic w.an (-n)
  apply w.invariant (f := fun z => mode B φ T l z ^ n.toNat * mode B φ T (-n) z ^ l.toNat)
    (fun z hz => ((h1 z hz).pow _).mul ((h2 z hz).pow _))
  intro z hz v a hd
  have d1 := (h1 z hz).differentiableAt
  have d2 := (h2 z hz).differentiableAt
  rw [fderiv_fun_mul (d1.fun_pow _) (d2.fun_pow _), fderiv_fun_pow _ d1, fderiv_fun_pow _ d2]
  simp only [add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, hd, Int.cast_neg]
  have en : (n.toNat : ℂ) = n := by exact_mod_cast Int.toNat_of_nonneg hn.le
  have el : (l.toNat : ℂ) = l := by exact_mod_cast Int.toNat_of_nonneg hl.le
  have ep (z : ℂ) (k : ℤ) (hk : 0 < k) : z ^ k.toNat = z ^ (k.toNat - 1) * z := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k.toNat)]
  rw [en, el, ep _ _ hn, ep _ _ hl]
  ring

/-- At a critical point `∇p = 0`, because `dT = 0` there. -/
theorem dp_zero (hx : x ∈ U) (hc : Critical U Γ s D x) : gradient p x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [← fderiv_eq_inner_gradient]
  exact w.per.dp_eq_zero w.eq w.an hx (by rw [hc _ w.period, zero_apply])

/-- At a critical point where `dc_l = 0` for all `l > 0`, both `∇p` and `∇F`
vanish. -/
theorem flat (hx : x ∈ U) (hc : Critical U Γ s D x)
    (hz : ∀ l : ℤ, 0 < l → fderiv ℝ (mode B φ T l) x = 0) :
    gradient p x = 0 ∧ gradient (F B) x = 0 := by
  refine ⟨w.dp_zero hx hc,(inner_self_eq_zero (𝕜 := ℝ)).mp ?_⟩
  rw [← fderiv_eq_inner_gradient]
  apply w.per.recover w.an hx
  intro n hn
  rcases hn.eq_or_lt with rfl|hn
  · rw [w.zero_mode.critical hx hc, zero_apply]
  rw [hz n hn, zero_apply]

end WaveBand
end QS.Analytic
