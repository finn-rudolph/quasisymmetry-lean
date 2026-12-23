module

public import QS.Proofs.PlaceMixtureLineSelect
public import QS.Proofs.PlaceMixtureLineCheck
public import QS.Proofs.PlaceMixtureLineUse

/-! The fast and linear pole comparison uses the higher M equations instead of an auxiliary
fourth-order Q residual. The spin limit t belongs to the linear
pole. The fast pole supplies only shared profile constraints. -/

public section

namespace QS.PressurePlace

open Pole LiftJet
open scoped LaurentSeries WithZero

namespace LiftJet.Line.Mix.Slope

theorem Given.reject {b : Slope} {e : ℕ → ℂ} {A : ℂ} {s : Taylor.Bounded.Series}
    (h : b.Given e A s) : False := by
  cases b with
  | left =>
    have rows := h.test_zero left_ok
    exact HalfUnit.LinearLeft.reject rows.1 rows.2.1 rows.2.2.1 rows.2.2.2.1
  | right =>
    have rows := h.test_zero right_ok
    exact HalfUnit.LinearRight.reject (h.unguard (by decide +kernel) rows.1)
      (h.unguard (by decide +kernel) rows.2.1) (h.unguard (by decide +kernel) rows.2.2.1)

end LiftJet.Line.Mix.Slope

theorem Orbit.finite_cases {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    (hf : SomeAt (d.coord s 0) fun v =>
      Fst d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3))
    (hl : SomeAt (d.coord s 0) fun v => ∃ y,
      Lin d.profiles v (d.coord s 0) (d.germX s) (d.coord s 2 - d.germX s) (d.coord s 3) y) : False := by
  obtain ⟨_,hv,hk,hf⟩ := hf
  have hc := a.fast_fourth hv hk hf
  obtain ⟨v,hv,hk,y,hl⟩ := hl
  obtain ⟨A,t,u,rfl,l⟩ := Line.Mix.at_orbit a hv hk hl
  obtain ⟨Z,hZ,H⟩ := Line.Mix.test a hv hk hl
  have he : Z = d.profiles.n*t := hZ.unique ((limit_const v _).mul l.lim hv) hv
  subst Z
  have h := K.select hf.1 hc hl.1 H
  obtain ⟨_,_,hb⟩ := Line.Mix.select (a := a) l hf.1 h
  exact hb.reject

end QS.PressurePlace
