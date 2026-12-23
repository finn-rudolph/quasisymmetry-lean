module

public import QS.Proofs.PlaceMixtureHalfCheck
public import QS.Proofs.PlaceMixtureLineUse

/-! The two finite elimination problems of the half-speed test. The fast branch uses M₁ through M₅
and the resonant equations. The linear branches also have both second-order partner
constraints in LinearCase. The independent bounded spin variable is t. -/

public section

namespace QS.PressurePlace

open Pole LiftJet
open scoped LaurentSeries WithZero

namespace Pole.HalfSeries

variable {p : PressureProfiles} {e : ℕ → ℂ} {j t y L : ℂ}
  {s : Line.Taylor.Bounded.Series}

/-- Fast partner. After M₁,M₂,M₃ and R₂, eliminate B and Z using Q₃, M₄ and M₅. -/
theorem fast_end (h : Jet p e j t s)
    (hf : FastCase (dCoef p) (Hcoef p) (Wcoef p) (starCoef p)) : False := by
  have rows := (Partner.from_fast h hf).test_zero Partner.fast_ok
  exact HalfUnit.Fast.reject rows.1 rows.2.1 rows.2.2.1

/-- Linear partner. L is the linear spin times n, independent of t.
M₁,R₂,Q₃,M₄ and the two partner equations suffice. -/
theorem linear_end (h : Jet p e j t s) (hl : LinearCase p y L) : False := by
  rcases Partner.from_linear h hl with l|l
  · have rows := l.test_zero Partner.left_ok
    exact HalfUnit.Left.reject rows.1 rows.2.1 rows.2.2.1 rows.2.2.2.1
  have rows := l.test_zero Partner.right_ok
  exact HalfUnit.Right.reject rows.1 rows.2.1 rows.2.2.1 rows.2.2.2.1

end Pole.HalfSeries

theorem Orbit.half_cases {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    (hb : SomeAt (d.coord s 0) (fun v =>
      B d.profiles v (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) ∧
      Half (delta d.profiles) (Ccoef d.profiles)))
    (hf : (SomeAt (d.coord s 0) fun v =>
      Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3)) ∨
      (SomeAt (d.coord s 0) fun v => ∃ y,
        Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y))
    (ht : ThreeRows (dCoef d.profiles) (Hcoef d.profiles) (Wcoef d.profiles)) : False := by
  obtain ⟨v,hv,hk,h,hh⟩ := hb
  obtain ⟨j,l⟩ := HalfSeries.extract a hv hk h.1 hh
  obtain ⟨_,_,u⟩ := l.jet
  rcases hf with ⟨_,hv,hk,hf⟩|⟨_,hv,hk,y,hl⟩
  · exact HalfSeries.fast_end u (HalfSeries.fast hh ht hf.1 (a.fast_fourth hv hk hf))
  obtain ⟨_,_,H⟩ := Line.Mix.test a hv hk hl
  exact HalfSeries.linear_end u (HalfSeries.linear hh ht hl.1 H)

end QS.PressurePlace
