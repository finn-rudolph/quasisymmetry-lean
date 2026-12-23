module

public import QS.Proofs.TransverseSeventhLower

/-! The comparison at the actual inputs. The V hypothesis gives the
undifferentiated equation. Passing to the boundary removes exactly the
lower weights, including both corrections to the disk row. -/

public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert Signed
open ParticularAlg.Fast.Branch.Signed

noncomputable section

variable [CharZero LField] {z : Jet LField}

private theorem specialize {u : Signed z} {a b d : LField}
    (h : u.Small (factor z * (a - (b + d)))) (ha : a = 0) :
    u.Small (factor z * b + factor z * d) := by
  rw [ha,mul_sub,mul_zero,mul_add] at h
  simpa only [zero_sub,neg_neg] using (show u.Small 0 from ⟨0,0,by simp⟩).sub h

variable (u : Signed z)

theorem boundary (hk : z.K*z.r = 1) (hn : z.N = 0)
    (hc : z.K*c z^2 = y z*(1-u.t^2)) (P T : ℕ → u.R) (h : Jets u P T)
    (C : ℕ → ℂ) (hC : (fun i => algebraMap ℂ LField (C i)) = restrict (params z)) :
    u.chart.Boundary (NRow.formula 0 0 u.chart.y u.chart.x u.chart.t
      (algebraMap ℂ _ u.j) (algebraMap ℂ _ (2:ℂ)⁻¹)
      (fun i => algebraMap ℂ _ (C i)) P T) := by
  obtain ⟨p,hp,e⟩ := Read.corrected z
  rw [hn,mul_zero] at e
  have hh := specialize (h.lower hk hc hp) e
  have hs := support
  rw [Bool.and_eq_true] at hs
  have hl := norm_eq u hk hc
  have a := h.project_sum hc hl (params z) NRow.plain hs.1
  have b := h.project_sum hc hl (params z) NRow.mixed hs.2
  apply u.boundary
  change u.Small (u.R.val (NRow.formula _ _ _ _ _ _ _ _ _ _))
  simp only [NRow.map_formula,map_zero,u.R.val.commutes]
  rw [hC,NRow.formula,NRow.value]
  have hr : rawSlots u false z.K z.r (params z) = input z := rfl
  rw [hr] at a
  rw [cart,iso,← a,← b] at hh
  simp only [normalized,Bool.false_eq_true,↓reduceIte] at hh
  simp only [show u.R.val u.chart.x = x z from rfl,show u.R.val u.chart.y = y z from rfl,
    show u.R.val u.chart.t = u.t from rfl,show algebraMap ℂ LField u.j = u.i from rfl,
    show algebraMap ℂ LField (2:ℂ)⁻¹ = NRow.halfUnit from rfl]
  have coe (v : u.R) : u.R.val v = v.val := rfl
  simp only [coe]
  with_reducible_and_instances exact hh

end
end QS.RankTransverse.V.Fast.Angle.Seventh
