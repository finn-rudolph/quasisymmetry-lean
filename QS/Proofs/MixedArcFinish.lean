module

public import QS.Proofs.MixedArcHigh
public import QS.Proofs.MixedArcLastEnd
public import QS.Proofs.MixedArcLineEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
Moving-arc exclusion for `BinormalMixedRigidity`. Write G = x² + y².

* MixedArcReduction rules out algebraic dependence of G on w via MixedArcDependent
  and MixedArcCurve. This uses the two angular comparisons and a pole of w.
* MixedArcProjection tests a simultaneous pole of w, G and m with the ratios
  w/G and G/m² free. MixedArcHigh rules out the remaining case in which the two
  squares in G have higher poles and cancel. Thus m is algebraic over w and G.
* On this surface MixedArcLastEnd excludes a free pair w, m by testing the pole
  of w over m. For algebraic m over w, MixedArcLineEnd uses the pole of w over
  x/w² and transfers it to the field over x when the line slope is a unit.

Only the last step from the differential field to formal series needs the real
center conditions. The rank assumptions and the row data are unchanged.
-/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {v : Place K} {I L N w iw m f x y : K} {D : K → K} {c : Profile}

/-- High-angle projection chart. Here L = w/G, N = G/m² are independent
and have order zero, while ord m = −1. The two components of the angular
vector have cancelling poles of the same order d < −1. -/
theorem high_projection_false {d : ℚ} (h : HighProjection v I L N c w iw m f x y d) :
    False := h.impossible

/-- The independent pair w, G generates a field over which m is algebraic. -/
theorem System.algebraic_m (s : System D I c w iw m f x y) :
    IsAlgebraic (base I w (x^2+y^2)) m := by
  by_contra hm
  obtain ⟨v,L,N,d,_,h⟩ := high_projection s hm
  exact high_projection_false h

variable {F : IntermediateField ℝ K}

/-- At a pole of w over a free second coordinate, test m first.
If m is algebraic over w, use the line y = Bx − w/2 and test x/w² or x. -/
theorem surface_false (s : System D I c w iw m f x y)
    (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S)
    (h : ClosedArc D I w m f x y F) (ha : ∀ a ∈ F, IsAlgebraic (base I w (x^2+y^2)) a) :
    False := by
  obtain ⟨B,R,l⟩ := line_exists s h ha (s.mass_algebraic h ha hfg)
  exact l.impossible

theorem exclude (s : System D I c w iw m f x y) : False := by
  obtain ⟨F,hfg,hi,hw,hm,hx,hy,hf,hcl,ha⟩ := s.surface_field s.algebraic_m
  exact surface_false s hfg ⟨hi,hw,hm,hf,hx,hy,hcl⟩ ha

theorem formal : FormalMovingArc := by
  apply formal_of_field
  intro D I c w iw m f x y s
  letI : CharZero (LaurentSeries ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (LaurentSeries ℂ)).injective
  exact exclude s

end
end QS.RankMixed.MixedArc
