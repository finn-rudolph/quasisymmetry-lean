module

public import QS.Proofs.AlgStarNIdentity
import Mathlib.Tactic.Ring

/-! The N row of the p chart in `TransverseKernelRigidity` and `ParticularAlgebraicity`.
The signed lift of C₄₃ uses 360 and the common section polynomial
uses 480. The exact ratio is 3/4 at every centre. In the particular case this is an
identity of series before applying the logarithmic equation, which
leaves the resonant coefficient at index ten free. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open NRow (euler jet)

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K]

/-- The actual weight-seven series, with the original factor 360.
The profile entries can come from either rank. -/
def nSource (p : Input K) (j : ℂ) (v : ℕ → ℂ) :=
  NRow.formula 0 0 p.y p.x p.t (algebraMap ℂ _ j) (algebraMap ℂ _ (2:ℂ)⁻¹)
    (fun n => algebraMap ℂ _ (v n))
    (jet euler p.L (p.a-p.b)) (jet euler p.L (p.a+p.b))

private theorem profile_h_cleared (v : ℕ → ℂ) :
    16*profileH v = 48*v 3*v 32 + 13*profileD v^2 +
      72*profileD v*(v 25-v 27) - 53*profileD v + 288*(v 25-v 27)^2 -
      144*(v 25-v 27) - 144*v 26^2 - 144*v 28 + 144*v 30 + 58 := by
  unfold profileH
  ring

/-- Exact normalization of the N row on any signed section. Neither the frequency relation nor a
nonzero coordinate is needed. -/
theorem n_exact (p : Input K) (v : ℕ → ℂ) (j : ℂ) (hj : j^2 = -1)
    (hd : p.d = algebraMap ℂ K (profileD v)) (hh : p.h = algebraMap ℂ K (profileH v))
    (hf : p.Flow) :
    nSource p j v = PowerSeries.C (algebraMap ℂ K (3/4:ℂ)) * p.residual := by
  let ι := algebraMap ℂ (PowerSeries K)
  have he := Normalization.weighted p (ι j) (ι (192:ℂ)⁻¹) (fun n => ι (v n))
    (by rw [← map_pow,hj,map_neg,map_one])
    (by rw [← map_ofNat ι 192,← map_mul,mul_inv_cancel₀ (by norm_num),map_one]) hf
    (by
      rw [hd,← PowerSeries.algebraMap_apply]
      simp only [ι,profileD,Symbols.profile,Symbols.Form.value,Symbols.Form.scale,
        Int.cast_ofNat,map_sub,map_add,map_mul,map_ofNat])
    (by
      rw [hh,hd,← PowerSeries.algebraMap_apply,← PowerSeries.algebraMap_apply]
      simpa only [ι,map_mul,map_pow,map_sub,map_add,map_ofNat] using
        congrArg ι (profile_h_cleared v))
  have hw : 96*ι (192:ℂ)⁻¹ = ι (2:ℂ)⁻¹ := by
    rw [← map_ofNat ι 96,← map_mul]
    norm_num
  have hc : 4*ι (3/4:ℂ) = 3 := by
    rw [← map_ofNat ι 4,← map_mul,← map_ofNat ι 3]
    norm_num
  have hn : (4*192^7 : PowerSeries K) ≠ 0 := by
    rw [← map_ofNat ι 4,← map_ofNat ι 192,← map_pow,← map_mul]
    exact (map_ne_zero_iff ι ι.injective).mpr (by norm_num)
  rw [hw] at he
  change 4*192^7*nSource p j v = 3*192^7*p.residual at he
  apply mul_left_cancel₀ hn
  rw [he,← PowerSeries.algebraMap_apply,← mul_assoc,
    mul_right_comm (4:PowerSeries K) _ (ι (3/4:ℂ)),hc]

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open StarSeries

variable {K : Type} [Field K] [Algebra ℂ K] {d : PressureData} {J : Set ℝ}
    {s : ℝ} {h : Chart d J s} {u : Signed (polar h)}
    {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular} (p : Path f χ (residual d s) K)

/-- The profile from the full lift agrees definitionally with the
39-variable model constants on all entries used in d and h (the largest is 37). -/
theorem n_normalization (hf : p.sectionInput.Flow) :
    p.nSeries = PowerSeries.C (algebraMap ℂ K (3/4:ℂ)) * p.sectionInput.residual :=
  n_exact p.sectionInput (NRow.profile d s) u.j u.sq rfl rfl hf

theorem n_reduced (hf : p.sectionInput.Flow) :
    ∃ c : K, c ≠ 0 ∧ p.nSeries = PowerSeries.C c * p.sectionInput.residual :=
  ⟨_,(map_ne_zero_iff _ (algebraMap ℂ K).injective).mpr (by norm_num),p.n_normalization hf⟩

end QS.ParticularAlg.Fast.Branch.Signed.Path
