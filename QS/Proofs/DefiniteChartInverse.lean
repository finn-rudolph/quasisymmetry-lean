module

public import QS.Proofs.DefiniteChartProfile
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! A smooth inverse on a smaller transverse disk. Both coordinate changes
are inverted in two dimensions, leaving the full longitude unrestricted. -/

@[expose] public section

namespace QS.DefiniteDisk.Chart

open Set Filter
open scoped ContDiff Topology

structure Inverse (F G : ℝ × ℝ → ℝ × ℝ) (r δ : ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ G (disc δ)
  zero : G 0 = 0
  maps : MapsTo G (disc δ) (disc r)
  right : ∀ z ∈ disc δ, F (G z) = z
  deriv : ∀ z ∈ disc δ, ∀ v, fderiv ℝ G z (fderiv ℝ F (G z) v) = v

variable {F G : ℝ × ℝ → ℝ × ℝ} {r δ : ℝ}

theorem Inverse.inj (h : Inverse F G r δ) : InjOn G (disc δ) := by
  intro z hz w hw he
  rw [← h.right z hz, ← h.right w hw, he]

theorem Inverse.bij (h : Inverse F G r δ) {z : ℝ × ℝ} (hz : z ∈ disc δ) :
    Function.Bijective (fderiv ℝ G z) := by
  have hs : Function.Surjective (fderiv ℝ G z).toLinearMap :=
    fun v => ⟨_, h.deriv z hz v⟩
  exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩

theorem exists_inverse (hr : 0 < r) (hF : ContDiffOn ℝ ∞ F (disc r)) (h0 : F 0 = 0)
    (hinj : Function.Injective (fderiv ℝ F 0)) :
    ∃ (δ : ℝ) (G : ℝ × ℝ → ℝ × ℝ), 0 < δ ∧ Inverse F G r δ := by
  have hFr : ∀ z ∈ disc r, ContDiffAt ℝ ∞ F z :=
    fun _ hz => hF.contDiffAt ((open_disc _).mem_nhds hz)
  have hFc := hFr 0 (zero_disc hr)
  have hs := LinearMap.surjective_of_injective (f := (fderiv ℝ F 0).toLinearMap) hinj
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℝ F 0)
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hs)
  have hd : HasFDerivAt F (e : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 :=
    (hFc.differentiableAt (by simp)).hasFDerivAt
  let P := hFc.toOpenPartialHomeomorph F hd (by simp)
  have hsrc : (0 : ℝ × ℝ) ∈ P.source := hFc.mem_toOpenPartialHomeomorph_source _ _
  have htgt : (0 : ℝ × ℝ) ∈ P.target := h0 ▸
    (show F 0 ∈ P.target from P.map_source hsrc)
  have hz : P.symm 0 = 0 := by
    have : P.symm (F 0) = 0 := P.left_inv hsrc
    rwa [h0] at this
  let E := range (fun a : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) => (a : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)))
  have hE : E ∈ 𝓝 (fderiv ℝ F 0) := ContinuousLinearEquiv.isOpen.mem_nhds ⟨e, hd.fderiv.symm⟩
  have hc := P.symm.continuousAt htgt
  have hc0 : Tendsto P.symm (𝓝 0) (𝓝 0) := by simpa only [hz] using hc.tendsto
  have hev : ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), z ∈ P.target ∧ P.symm z ∈ disc r ∧
      fderiv ℝ F (P.symm z) ∈ E :=
    (P.open_target.eventually_mem htgt).and
      ((hc0.eventually ((open_disc _).eventually_mem (zero_disc hr))).and
        (hc0.eventually ((hFc.continuousAt_fderiv (by simp)).eventually_mem hE)))
  obtain ⟨δ, hδ, hsub⟩ := small_disc hev
  have hsm : ∀ z ∈ disc δ, ContDiffAt ℝ ∞ P.symm z := by
    intro z hm
    obtain ⟨ht, hrz, a, ha⟩ := hsub z hm
    apply P.contDiffAt_symm ht (f₀' := a) _ (hFr _ hrz)
    dsimp only at ha
    rw [ha]
    exact ((hFr _ hrz).differentiableAt (by simp)).hasFDerivAt
  refine ⟨δ, P.symm, hδ, fun z hm => (hsm z hm).contDiffWithinAt, hz,
    fun z hm => (hsub z hm).2.1, fun z hm => P.right_inv (hsub z hm).1, ?_⟩
  intro z hm v
  obtain ⟨ht, hrz, -⟩ := hsub z hm
  have heq : (P.symm ∘ F) =ᶠ[𝓝 (P.symm z)] id :=
    eventually_of_mem (P.open_source.mem_nhds (P.map_target ht)) fun _ hx => P.left_inv hx
  have hdf : DifferentiableAt ℝ P.symm (F (P.symm z)) := by
    rw [show F (P.symm z) = z from P.right_inv ht]
    exact (hsm z hm).differentiableAt (by simp)
  have hcomp := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp _ hdf ((hFr _ hrz).differentiableAt (by simp)),
    show F (P.symm z) = z from P.right_inv ht, fderiv_id] at hcomp
  exact DFunLike.congr_fun hcomp v

/-- Differentiate a variable linear transformation at the origin by holding its coefficients fixed. -/
theorem injective_at_zero {L : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : DifferentiableAt ℝ F 0) (hL : ∀ v, DifferentiableAt ℝ (fun z => L z v) 0)
    (heq : ∀ (t : ℝ) v, F (t • v) = t • L (t • v) v)
    (hinj : Function.Injective (L 0)) : Function.Injective (fderiv ℝ F 0) := by
  suffices h : ∀ v, fderiv ℝ F 0 v = L 0 v by
    intro u v he
    exact hinj (by rwa [← h, ← h])
  intro v
  have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
  have h1 : HasDerivAt (fun t : ℝ => F (t • v)) (fderiv ℝ F 0 v) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul ℝ v).symm
  have h2 := (hasDerivAt_id' (0 : ℝ)).smul
    ((hL v).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (zero_smul ℝ v).symm)
  apply h1.unique
  simpa only [heq, Function.comp_def, zero_smul, one_smul, add_zero, zero_add] using! h2

end QS.DefiniteDisk.Chart
