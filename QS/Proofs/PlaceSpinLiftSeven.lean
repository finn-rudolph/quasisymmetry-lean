module

public import QS.Proofs.PlaceSpinLiftSevenData
public import QS.Proofs.PlaceSpinLiftSevenCheck
public import QS.Proofs.PlaceSpinLiftDropVerify

/-! No pole of ratio −7/16. The first projection of the lowered
quartic already contradicts the other rows. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

theorem Data.exclude (l : Data h v x p Y e j t .seven)
    (hb : v (k⁻¹ ^ (2 : ℤ) * eval (jet h x p Y e) Drop.band) ≤ 1) : False := by
  obtain ⟨c,l',hn,hb'⟩ := l.with_band hb
  obtain ⟨X,P,U,m⟩ := l'.coeff
  have hf : Model.Fit h x p Y seven (args c j t X P U) c (Proj h v k⁻¹) :=
    m.fitAt rfl rfl rfl
  obtain ⟨hQ,hC,hM,hN,hZ⟩ := extracted l'.rows hn hf rfl
  have hD : sevenD.val (args c j t X P U) = 0 :=
    Drop.projected l'.zero hf band_degree hb'
  have he := (l'.legal X P U).seven_ok m.seventh seven_test
  simp only [val_subF,val_sc,Formula.val,hQ,hC,hM,hN,hZ,hD,mul_zero,add_zero] at he
  norm_num [val_sqF,Formula.val,args,l'.rows.motion.nn,l'.ht] at he

theorem no_seven {d : PressureData} {S : Set ℝ} {s : ℝ} (a : Orbit d S s)
    {w : Valuation (d.germField s) ℤᵐ⁰}
    (hc : Drop.Vanishes (Quartic.expanded d) S Quartic.row42)
    (l : Data a.curve w (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) j t .seven) :
    False := by
  have h := Drop.checked
  simp only [Bool.and_eq_true] at h
  exact l.exclude (Drop.band_bound a l h.2 (Drop.at_germ a h.1
    (Drop.lower_zero a.reg a.part a.rows.1 Drop.admissible) hc))

end
end QS.PressurePlace.LiftJet.Spin
