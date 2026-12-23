module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Time derivatives of trajectories and of the first variation of a flow, for an
autonomous smooth vector field `B` on an open set `U` of a real normed space.

* `lieCoeff B n`: `b₀ = id`, `bₙ₊₁ = D bₙ · B`. The Taylor coefficients of the flow in time are
  `bₙ / n!`. Write `aₙ = (B·∇)ⁿ⁻¹ B / n! = bₙ / n!` and `Aₙ = D aₙ`.
* `fderiv_lieCoeff_succ`: `D bₙ₊₁ = D²bₙ (B) + D bₙ ∘ DB` (symmetry of the second derivative).
* `iteratedDeriv_traj`: along a trajectory, `γ⁽ⁿ⁾ = bₙ ∘ γ`; `contDiffOn_traj`: `γ` is smooth.
* `hasDerivAt_flow_fderiv`: the variational equation `∂ₜ DₓΦₜ = DB(Φₜ) ∘ DₓΦₜ` for any smooth
  joint flow on an open domain.
* `iteratedDeriv_flow_fderiv`: `∂ₜⁿ DₓΦₜ(x) = D bₙ(Φₜ x) ∘ DₓΦₜ(x)`. -/

public section

namespace QS.MagneticTime

open Set Filter Metric
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `lieCoeff B n = (B·∇)ⁿ id`: `b₀ = id` and `bₙ₊₁ x = D bₙ(x) (B x)`. For `n ≥ 1` this is
`(B·∇)ⁿ⁻¹ B`, the `n`-th time derivative of the flow at time zero. -/
@[expose] noncomputable def lieCoeff (B : E → E) : ℕ → E → E
  | 0 => id
  | n + 1 => fun x => fderiv ℝ (lieCoeff B n) x (B x)

theorem lieCoeff_zero (B : E → E) : lieCoeff B 0 = id := rfl

theorem lieCoeff_succ (B : E → E) (n : ℕ) (x : E) :
    lieCoeff B (n + 1) x = fderiv ℝ (lieCoeff B n) x (B x) := rfl

theorem lieCoeff_one (B : E → E) (x : E) : lieCoeff B 1 x = B x := by
  rw [lieCoeff_succ, lieCoeff_zero, fderiv_id]
  rfl

theorem contDiffOn_lieCoeff {B : E → E} {U : Set E} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U) :
    ∀ n, ContDiffOn ℝ ∞ (lieCoeff B n) U
  | 0 => contDiffOn_id
  | n + 1 => ((contDiffOn_lieCoeff hU hB n).fderiv_of_isOpen hU (by simp)).clm_apply hB

private theorem hasFDerivAt_of_smoothOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {y : E} (hy : y ∈ U) :
    HasFDerivAt f (fderiv ℝ f y) y :=
  ((hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt

private theorem hasFDerivAt_fderiv_of_smoothOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : E → F} {U : Set E} (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {y : E}
    (hy : y ∈ U) : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) y) y :=
  (((hf.contDiffAt (hU.mem_nhds hy)).fderiv_right (m := 1) (by simp)).differentiableAt
    one_ne_zero).hasFDerivAt

/-- `D bₙ₊₁ = D²bₙ (B, ·) + D bₙ ∘ DB`, using the symmetry of `D²bₙ`. -/
theorem fderiv_lieCoeff_succ {B : E → E} {U : Set E} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (n : ℕ) {y : E} (hy : y ∈ U) :
    fderiv ℝ (lieCoeff B (n + 1)) y =
      fderiv ℝ (fderiv ℝ (lieCoeff B n)) y (B y) +
        (fderiv ℝ (lieCoeff B n) y).comp (fderiv ℝ B y) := by
  have hb := contDiffOn_lieCoeff hU hB n
  have h3 := (hasFDerivAt_fderiv_of_smoothOn hU hb hy).clm_apply (hasFDerivAt_of_smoothOn hU hB hy)
  have hfun : lieCoeff B (n + 1) = fun x => fderiv ℝ (lieCoeff B n) x (B x) := rfl
  rw [hfun, h3.fderiv]
  have hsym : IsSymmSndFDerivAt ℝ (lieCoeff B n) y :=
    (hb.contDiffAt (hU.mem_nhds hy)).isSymmSndFDerivAt (by simp)
  ext u
  have e1 : ((fderiv ℝ (lieCoeff B n) y).comp (fderiv ℝ B y) +
      (fderiv ℝ (fderiv ℝ (lieCoeff B n)) y).flip (B y)) u =
      fderiv ℝ (lieCoeff B n) y (fderiv ℝ B y u) + fderiv ℝ (fderiv ℝ (lieCoeff B n)) y u (B y) :=
    rfl
  have e2 : (fderiv ℝ (fderiv ℝ (lieCoeff B n)) y (B y) +
      (fderiv ℝ (lieCoeff B n) y).comp (fderiv ℝ B y)) u =
      fderiv ℝ (fderiv ℝ (lieCoeff B n)) y (B y) u + fderiv ℝ (lieCoeff B n) y (fderiv ℝ B y u) :=
    rfl
  rw [e1, e2, hsym u (B y), add_comm]

/-- Along a trajectory of `B` on an open set of times, `γ⁽ⁿ⁾ = bₙ ∘ γ`. -/
theorem iteratedDeriv_traj {B : E → E} {U : Set E} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    {γ : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hγU : MapsTo γ I U)
    (hγ : ∀ t ∈ I, HasDerivAt γ (B (γ t)) t) :
    ∀ n : ℕ, ∀ t ∈ I, iteratedDeriv n γ t = lieCoeff B n (γ t)
  | 0, t, _ => by simp [lieCoeff]
  | n + 1, t, ht => by
    have heq : iteratedDeriv n γ =ᶠ[𝓝 t] fun s => lieCoeff B n (γ s) :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs =>
        iteratedDeriv_traj hU hB hI hγU hγ n s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hb := hasFDerivAt_of_smoothOn hU (contDiffOn_lieCoeff hU hB n) (hγU ht)
    exact (hb.comp_hasDerivAt t (hγ t ht)).deriv

/-- A trajectory of a smooth field is smooth on its open time set. -/
theorem contDiffOn_traj {B : E → E} {U : Set E} (hB : ContDiffOn ℝ ∞ B U)
    {γ : ℝ → E} {I : Set ℝ} (hI : IsOpen I) (hγU : MapsTo γ I U)
    (hγ : ∀ t ∈ I, HasDerivAt γ (B (γ t)) t) : ContDiffOn ℝ ∞ γ I := by
  have hderiv : EqOn (deriv γ) (B ∘ γ) I := fun t ht => (hγ t ht).deriv
  have hdiff : DifferentiableOn ℝ γ I := fun t ht =>
    (hγ t ht).differentiableAt.differentiableWithinAt
  rw [contDiffOn_infty]
  intro k
  induction k with
  | zero => exact contDiffOn_zero.2 hdiff.continuousOn
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨hdiff, by simp, ?_⟩
    refine ContDiffOn.congr ?_ hderiv
    exact (hB.of_le (by exact_mod_cast le_top)).comp ih hγU

section Flow

variable {B : E → E} {U : Set E} {G : ℝ × E → E} {D : Set (ℝ × E)}

private theorem hasDerivAt_prod_left (s : ℝ) (x : E) :
    HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : E)) s :=
  (hasDerivAt_id s).prodMk (hasDerivAt_const s x)

/-- The spatial derivative of a joint map is its full derivative composed with `inr`. -/
private theorem fderiv_slice (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) {s : ℝ} {x : E}
    (hz : (s, x) ∈ D) :
    fderiv ℝ (fun y => G (s, y)) x = (fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
  ((hasFDerivAt_of_smoothOn hD hG hz).comp x (hasFDerivAt_prodMk_right s x)).fderiv

/-- The time derivative of a joint flow is its full derivative on `(1, 0)`. -/
private theorem fderiv_time (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D)
    (hvel : ∀ z ∈ D, HasDerivAt (fun s => G (s, z.2)) (B (G z)) z.1) {z : ℝ × E} (hz : z ∈ D) :
    fderiv ℝ G z ((1 : ℝ), (0 : E)) = B (G z) := by
  have h1 := (hasFDerivAt_of_smoothOn hD hG hz).comp_hasDerivAt z.1
    (hasDerivAt_prod_left z.1 z.2)
  exact h1.unique (hvel z hz)

/-- **Variational equation** for a smooth joint flow on an open domain. -/
theorem hasDerivAt_flow_fderiv (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) (hGU : MapsTo G D U)
    (hvel : ∀ z ∈ D, HasDerivAt (fun s => G (s, z.2)) (B (G z)) z.1)
    {t : ℝ} {x : E} (hz : (t, x) ∈ D) :
    HasDerivAt (fun s => fderiv ℝ (fun y => G (s, y)) x)
      ((fderiv ℝ B (G (t, x))).comp (fderiv ℝ (fun y => G (t, y)) x)) t := by
  set z : ℝ × E := (t, x) with hzdef
  have hT : IsOpen {s : ℝ | (s, x) ∈ D} := hD.preimage (by fun_prop)
  have hevent : (fun s => fderiv ℝ (fun y => G (s, y)) x) =ᶠ[𝓝 t]
      fun s => (fderiv ℝ G (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
    Filter.eventually_of_mem (hT.mem_nhds hz) fun s hs => fderiv_slice hD hG hs
  have hD2 := hasFDerivAt_fderiv_of_smoothOn hD hG hz
  have h1 : HasDerivAt (fun s => fderiv ℝ G (s, x))
      (fderiv ℝ (fderiv ℝ G) z ((1 : ℝ), (0 : E))) t :=
    hD2.comp_hasDerivAt t (hasDerivAt_prod_left t x)
  have h2 := (h1.clm_comp (hasDerivAt_const t (ContinuousLinearMap.inr ℝ ℝ E))).congr_of_eventuallyEq
    hevent
  rw [fderiv_slice hD hG hz]
  convert h2 using 1
  -- identify the derivative through the symmetry of `D²G`
  have hsym : IsSymmSndFDerivAt ℝ G z :=
    (hG.contDiffAt (hD.mem_nhds hz)).isSymmSndFDerivAt (by simp)
  -- `w ↦ DG(w)(1,0)` equals `B ∘ G` near `z`
  have hh : HasFDerivAt (fun w => fderiv ℝ G w ((1 : ℝ), (0 : E)))
      ((fderiv ℝ G z).comp 0 + (fderiv ℝ (fderiv ℝ G) z).flip ((1 : ℝ), (0 : E))) z :=
    hD2.clm_apply (hasFDerivAt_const _ z)
  have hBG : HasFDerivAt (fun w => B (G w)) ((fderiv ℝ B (G z)).comp (fderiv ℝ G z)) z :=
    (hasFDerivAt_of_smoothOn hU hB (hGU hz)).comp z (hasFDerivAt_of_smoothOn hD hG hz)
  have hev2 : (fun w => fderiv ℝ G w ((1 : ℝ), (0 : E))) =ᶠ[𝓝 z] fun w => B (G w) :=
    Filter.eventually_of_mem (hD.mem_nhds hz) fun w hw => fderiv_time hD hG hvel hw
  have huniq := (hh.congr_of_eventuallyEq hev2.symm).unique hBG
  ext v
  have hv := congrArg (fun L => L (ContinuousLinearMap.inr ℝ ℝ E v)) huniq
  simp only [ContinuousLinearMap.comp_zero,
     zero_add, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply] at hv
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.comp_zero, add_zero]
  rw [hsym, ← hv]

/-- **Time derivatives of the first variation**: `∂ₜⁿ DₓΦₜ(x) = D bₙ(Φₜ x) ∘ DₓΦₜ(x)`. -/
theorem iteratedDeriv_flow_fderiv (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) (hGU : MapsTo G D U)
    (hvel : ∀ z ∈ D, HasDerivAt (fun s => G (s, z.2)) (B (G z)) z.1) (x : E) :
    ∀ n : ℕ, ∀ t : ℝ, (t, x) ∈ D →
      iteratedDeriv n (fun s => fderiv ℝ (fun y => G (s, y)) x) t =
        (fderiv ℝ (lieCoeff B n) (G (t, x))).comp (fderiv ℝ (fun y => G (t, y)) x)
  | 0, t, _ => by
    rw [iteratedDeriv_zero, lieCoeff_zero, fderiv_id, ContinuousLinearMap.id_comp]
  | n + 1, t, hz => by
    have hT : IsOpen {s : ℝ | (s, x) ∈ D} := hD.preimage (by fun_prop)
    have heq : iteratedDeriv n (fun s => fderiv ℝ (fun y => G (s, y)) x) =ᶠ[𝓝 t]
        fun s => (fderiv ℝ (lieCoeff B n) (G (s, x))).comp (fderiv ℝ (fun y => G (s, y)) x) :=
      Filter.eventually_of_mem (hT.mem_nhds hz) fun s hs =>
        iteratedDeriv_flow_fderiv hU hB hD hG hGU hvel x n s hs
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have hy : G (t, x) ∈ U := hGU hz
    have hc : HasDerivAt (fun s => fderiv ℝ (lieCoeff B n) (G (s, x)))
        (fderiv ℝ (fderiv ℝ (lieCoeff B n)) (G (t, x)) (B (G (t, x)))) t :=
      (hasFDerivAt_fderiv_of_smoothOn hU (contDiffOn_lieCoeff hU hB n) hy).comp_hasDerivAt t
        (hvel (t, x) hz)
    have hd := hasDerivAt_flow_fderiv hU hB hD hG hGU hvel hz
    rw [(hc.clm_comp hd).deriv, fderiv_lieCoeff_succ hU hB n hy, ContinuousLinearMap.add_comp,
      ContinuousLinearMap.comp_assoc]

/-- The first variation is smooth in time on the open time fibre. -/
theorem contDiffOn_flow_fderiv (hD : IsOpen D) (hG : ContDiffOn ℝ ∞ G D) (x : E) :
    ContDiffOn ℝ ∞ (fun s => fderiv ℝ (fun y => G (s, y)) x) {s : ℝ | (s, x) ∈ D} := by
  have hmaps : MapsTo (fun s : ℝ => (s, x)) {s : ℝ | (s, x) ∈ D} D := fun s hs => hs
  have h1 : ContDiffOn ℝ ∞ (fun s => fderiv ℝ G (s, x)) {s : ℝ | (s, x) ∈ D} :=
    (hG.fderiv_of_isOpen hD (by simp)).comp (by fun_prop : ContDiff ℝ ∞ fun s : ℝ => (s, x)).contDiffOn
      hmaps
  refine (h1.clm_comp (contDiffOn_const (c := ContinuousLinearMap.inr ℝ ℝ E))).congr
    fun s hs => ?_
  exact fderiv_slice hD hG hs

end Flow

end QS.MagneticTime
