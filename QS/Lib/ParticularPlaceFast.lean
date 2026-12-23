module

public import QS.Lib.ParticularPlaceFastGlobal
public import QS.Lib.ParticularPlaceFastNorm

/-! Exclusion of pure fast poles using `Fast.Lift`. No regularity of Dp at finite curvature or real
continuation is required. -/

public section

namespace QS.PressurePlace.Fast

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {t L N A z W K b : F}
  {s : ℂ}

-- Reduce the two compactness identities involving the same normalized
-- coordinate in four different field expressions in one place.
set_option maxHeartbeats 500000 in
theorem exclude (m : Motion h n x p Y) (f : FiniteData n k x p Y)
    (hf : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → 1 < v k → Lift v n s k x (p - x) Y) : False := by
  obtain ⟨β, ha⟩ := f.affine (s := s) m fun v hv hk => (hf v hv hk).1
  obtain ⟨c, R, e, M, hk, hw, he, hg⟩ := relations (β := β) m f hf ha
  have hn := pow_ne_zero 2 m.nn
  have hz := h.diff_quadratic m.nk hn hk
  have hu := coord_shape ((map_ne_zero (algebraMap ℂ F)).mpr hn) (pow_ne_zero 2 m.nk) x
  obtain ⟨he0, h₂, h₁, h₀⟩ := shapes (b := β) (R := R) (e := e) hn hz hk hu hw he
  rw [he0, map_zero] at he
  have hh := norm_eq (W := p - algebraMap ℂ F β * x) (x := x) (z := coord (k ^ 2) (algebraMap ℂ F (n ^ 2)) x) (pow_ne_zero 2 m.nk) (map_pow (algebraMap ℂ F) n 2) ha hu hw he
    (M := algebraMap ℂ F M) (by rwa [sub_add_cancel])
  exact impossible hn h₂ h₁ h₀ (norm_coeff (M := M) (R := R) (b := β) (n := n) (t := s) hz hk hh)

end QS.PressurePlace.Fast
