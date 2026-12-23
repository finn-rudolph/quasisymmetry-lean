module

public import QS.Proofs.ZeroJoinHighCoeff
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-! The complex square root is only taken at scalar nonzero frequencies.
Either choice would work. The inverse tends to zero, with all spatial
derivatives zero. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology Set Fixed
open scoped ContDiff
noncomputable section

theorem freq_norm (n : ℤ) : ‖freq n‖ = |(n:ℝ)| := by
  simp [freq,Complex.norm_intCast]

namespace Plane

variable {b : Plane}

private def constRaw (b : Plane) (v : ℕ → ℂ) : b.raw :=
  ⟨fun j _ => v j,fun _ => contDiffOn_const⟩

private theorem const_d (b : Plane) (v : ℕ → ℂ) (i) : b.rawD.d i (b.constRaw v) = 0 := by
  apply Subtype.ext
  funext j x
  change (b.derivRaw i (b.constRaw v)).val j x = 0
  by_cases hx : x ∈ b.U
  · rw [b.deriv_in _ _ _ hx]
    change fderiv ℝ (fun _ : E3 => v j) x _ = _
    rw [fderiv_const_apply,zero_apply]
  · exact b.deriv_out _ _ _ hx

private def spatial {v : ℕ → ℂ} (hv : b.b.Mod v) : b.M :=
  ⟨b.constRaw v,Directions.core_const (b.const_d v) b.mild.zero_mem hv⟩

private theorem spatial_d {v : ℕ → ℂ} (hv : b.b.Mod v) (i) :
    b.meter.D.d i (spatial hv) = 0 := Subtype.ext (b.const_d v i)

theorem parameter {n : ℕ → ℤ} (hn : ∀ j, n j ≠ 0)
    (hs : Tendsto (fun j => |(n j : ℝ)|) atTop atTop)
    (hm : b.b.Mod (fun j => freq (n j))) :
    ∃ t : b.meter.Parameter, b.Rep (t.scale.l^2) (fun j _ => freq (n j)) := by
  let l := fun j => freq (n j) ^ ((2:ℂ)⁻¹)
  have hl (j) : l j ^ 2 = freq (n j) := Complex.cpow_ofNat_inv_pow _ 2
  have h₁ (j) : l j ≠ 0 := by
    have hh : freq (n j) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast hn j)
    exact fun h => hh (by rw [← hl,h]; simp)
  have h₂ (j) : ‖l j‖^2 = |(n j:ℝ)| := by rw [← norm_pow,hl,freq_norm]
  have h₃ : Tendsto (fun j => ‖l j‖) atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [hs.eventually (eventually_ge_atTop (r^2))] with j hj
    rw [← h₂ j] at hj
    exact le_of_sq_le_sq hj (norm_nonneg _)
  have h₄ : Tendsto (fun j => (l j)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    exact h₃.inv_tendsto_atTop
  have h₅ : b.b.Mod l := by
    intro d hd
    filter_upwards [hm d hd,h₃.eventually (eventually_ge_atTop 1)] with j hj hj'
    refine le_trans ?_ hj
    rw [freq_norm,← h₂ j]
    exact le_self_pow₀ hj' (by decide)
  let L := spatial h₅
  let H := spatial (Size.Mod.of_lim b.b h₄)
  have h₆ : H*L = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    funext j x
    exact inv_mul_cancel₀ (h₁ j)
  let t : b.meter.Parameter :=
    ⟨H,L,h₆,spatial_d _,spatial_d _,h₄⟩
  refine ⟨t,?_⟩
  rw [pow_two]
  exact ⟨L*L,rfl,fun j _ _ => (pow_two (l j)).symm.trans (hl j)⟩

end Plane
end
end QS.Meridian.High
