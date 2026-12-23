module

public import QS.Proofs.DefiniteChartData
public import QS.Proofs.DefiniteChartPull
import QS.Proofs.DefiniteChartField
import Mathlib.Analysis.Calculus.Deriv.Pow
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! The two uses of the primitive. On the Morse disk the Hamiltonian identity
determines the old transverse velocity. On the new disk its radial derivative
gives the volume normalization without computing a polar Jacobian at zero. -/

public section

namespace QS.DefiniteDisk.Chart

open Set Filter BoozerDisk
open scoped ContDiff Topology

theorem psi_deriv (z v : ℝ × ℝ) :
    fderiv ℝ ψ z v = z.1 * v.1 + z.2 * v.2 := by
  let p := fun t : ℝ => (z.1 + t * v.1, z.2 + t * v.2)
  have hp : p 0 = z := by simp [p]
  have h₁ := ((hasDerivAt_id' (0 : ℝ)).mul_const v.1).const_add z.1
  have h₂ := ((hasDerivAt_id' (0 : ℝ)).mul_const v.2).const_add z.2
  have hd : HasDerivAt p v 0 := by simpa [p] using! h₁.prodMk h₂
  apply ((smooth_psi.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd hp.symm).unique
  have ht := ((h₁.pow 2).add (h₂.pow 2)).div_const 2
  convert ht using 1
  · rfl
  · norm_num
    ring

variable {U Γ : Set E3} {B : E3 → E3} {p : E3 → ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {Ψ₀ : ℝ} {x : E3} {X : ℝ × ℝ × ℝ → E3}
  {c r δ : ℝ} {G P Q H : ℝ → ℝ} {q₀ j L : ℝ × ℝ → ℝ} {Z T V : ℝ × ℝ → ℝ × ℝ}

theorem MorseData.projected (hm : MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P)
    (hp : HasHamiltonianProjection B K Ψ X q₀ j Z) {z : ℝ × ℝ} (hz : z ∈ orbitDisk) :
    Z z = (c / j z) • R z := by
  have heq : diskPrimitive X Ψ =ᶠ[𝓝 z] fun w => Ψ₀ + c * ψ w :=
    eventually_of_mem (PrimitiveRank.isOpen_orbitDisk.mem_nhds hz)
      fun w hw => hm.primitive w hw 0
  have hd := (((smooth_psi.differentiable (by simp) z).hasFDerivAt).const_mul c).const_add Ψ₀
  have ham (w : ℝ × ℝ) := hp.hamiltonian z hz w
  simp only [heq.fderiv_eq, hd.fderiv, smul_apply, smul_eq_mul, psi_deriv] at ham
  have hu := ham (1,0)
  have hv := ham (0,1)
  have hn := hp.nonzero z hz
  simp only [Prod.smul_mk, R, smul_eq_mul]
  apply Prod.ext
  · dsimp only
    field_simp
    linarith
  · dsimp only
    field_simp
    linarith

theorem pull_primitive (hm : MorseData U Γ B p Φ K Ψ Ψ₀ x X c G P)
    (h : Straight q₀ j c r H Q T L) (hv : Inverse T V r δ) (hsub : disc r ⊆ orbitDisk)
    {y : ℝ × ℝ × ℝ} (hy : y ∈ tube δ) (hz : y.2 ≠ 0) :
    fderiv ℝ (Ψ ∘ (X ∘ pull L V)) y (0,y.2) = c / H (ψ (V y.2)) * q y.2 := by
  let f := fun w : ℝ × ℝ × ℝ => ψ (V w.2)
  have hs : ContDiffOn ℝ ∞ f (tube δ) :=
    smooth_psi.comp_contDiffOn (hv.smooth.comp contDiffOn_snd (fun _ hw => hw.2))
  have hd := (hs.contDiffAt ((open_tube _).mem_nhds hy)).differentiableAt (by simp)
  have he : (Ψ ∘ (X ∘ pull L V)) =ᶠ[𝓝 y] fun w => Ψ₀ + c * f w := by
    filter_upwards [(open_tube _).mem_nhds hy] with w hw
    exact hm.primitive _ (hsub (hv.maps hw.2)) _
  have hflux : (flux H ∘ f) =ᶠ[𝓝 y] ψ ∘ Prod.snd := by
    filter_upwards [(open_tube _).mem_nhds hy] with w hw
    exact inverse_flux h hv hw.2
  have hvn : V y.2 ≠ 0 := fun h0 =>
    hz ((hv.right _ hy.2).symm.trans ((congrArg T h0).trans h.T_zero))
  have hf : f y ∈ Ioo 0 r := ⟨half_pos (q_pos hvn), hv.maps hy.2⟩
  have hdf := (flux_deriv h.smooth_H hf).comp_hasFDerivAt y hd.hasFDerivAt
  have heq := hflux.fderiv_eq (𝕜 := ℝ)
  rw [hdf.fderiv, fderiv_comp _ (smooth_psi.differentiable (by simp) y.2)
    differentiableAt_snd] at heq
  have hval : H (f y) * fderiv ℝ f y (0,y.2) = q y.2 := by
    have e := DFunLike.congr_fun heq (0,y.2)
    simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, fderiv_snd,
      psi_deriv] at e
    simpa only [q, sq] using! e
  rw [he.fderiv_eq, ((hd.hasFDerivAt.const_mul c).const_add Ψ₀).fderiv, smul_apply,
    smul_eq_mul, ← hval]
  change _ = c / H (f y) * _
  have hn := (h.pos_H _ (Ioo_subset_Ico_self hf)).ne'
  field_simp

end QS.DefiniteDisk.Chart
