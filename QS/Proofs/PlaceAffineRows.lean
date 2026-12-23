module

public import QS.Proofs.PlaceAffineModels
public import QS.Lib.ParticularPlaceRaw
public import QS.Lib.ParticularPlaceM
public import QS.Lib.ParticularPlaceCWeight
import QS.Lib.CertSum

/-! Read coefficients of the three exact rows Q, C and M at an affine
pole. In both tests the odd coefficient of degree three in Q forces
b₁₁ = 0 without any higher-order lift or profile restrictions. -/

@[expose] public section

namespace QS.PressurePlace.Affine

open Cert Rows Face
open scoped LaurentSeries WithZero

noncomputable section

def erase : ℕ → Poly
  | 0 | 1 | 4 => Poly.num 1
  | i => Poly.var i

def rowAt (m : Model) (r : CPoly) (d : ℤ) := (coeff (m.pull r) d).subst 39 erase

structure Vanishes (m : Model) (u : ℕ → ℂ) : Prop where
  q : ∀ d, (rowAt m rowQ d).Represents u 0
  c : ∀ d, (rowAt m rowC d).Represents u 0
  mrow : ∀ d, (rowAt m rowM d).Represents u 0

theorem Model.Fits.rows {F : IntermediateField ℂ ℂ⸨X⸩} {k Z X P T : F} {h : Curve F k}
    {m : Model} {u w : ℕ → ℂ} {v : Valuation F ℤᵐ⁰}
    (mo : Motion h (w 2) X P T) (fit : m.Fits h Z X P T u w)
    (hv : IsPlace v) (hk : 1 < v k) (hz : v (Z / k) = 1)
    (hq : eval (jet h X P T w) rowQ = 0) (hc : eval (jet h X P T w) rowC = 0)
    (hm : eval (jet h X P T w) rowM = 0) : Vanishes m u := by
  have he (i : ℕ) : (erase i).Represents u (fixed u i) := by
    match i with
    | 0 | 1 | 4 => simpa [erase, fixed] using Poly.num_rep u 1
    | 2 | 3 | _ + 5 => exact Poly.var_rep _ _
  exact ⟨fun d => (fit.vanish mo hv hk hz hq d).subst 39 he,
    fun d => (fit.vanish mo hv hk hz hc d).subst 39 he,
    fun d => (fit.vanish mo hv hk hz hm d).subst 39 he⟩

def oddQ := ((Poly.var 2).mul (Poly.var 26)).times 6

theorem double_odd : (rowAt double rowQ 3).same oddQ = true := by decide +kernel
theorem linear_odd : (rowAt linear rowQ 3).same oddQ = true := by decide +kernel

theorem Vanishes.b11 {m : Model} {u : ℕ → ℂ} (h : Vanishes m u) (hn : u 2 ≠ 0)
    (ho : (rowAt m rowQ 3).same oddQ = true) : u 26 = 0 := by
  have he := (h.q 3).eq (((Poly.var_rep u 2).mul (Poly.var_rep u 26)).times 6) ho
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left (by norm_num))).resolve_left hn

end

end QS.PressurePlace.Affine
