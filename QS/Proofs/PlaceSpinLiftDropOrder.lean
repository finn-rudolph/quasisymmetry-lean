module

public import QS.Proofs.PlaceSpinLiftDropTransfer
public import QS.Proofs.PlaceSpinLiftSpinFit
import QS.Lib.ParticularPlaceSpinReady
import Mathlib.Tactic.Ring

/-! The discarded weights at most two cannot affect the projection
of the band at weight four. This comparison uses the actual place. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Drop

open Cert Face Rows PressureInput PressureRowModel PressureQuartic Quartic

noncomputable section

open scoped WithZero LaurentSeries

theorem band_small : band.all (fun r => decide (r.2 < 256^39)) = true := by decide +kernel

theorem band_bound {R : CPoly} {d : PressureData} {J : Set ℝ} {s : ℝ} (a : Orbit d J s)
    {v : Valuation (d.germField s) ℤᵐ⁰} {j t : ℂ}
    (l : Data a.curve v (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s) j t .seven)
    (hg : good (weight 1 0 1) flat 2 0 R = true)
    (ha : let y := jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) (coeff d s)
          eval y R = -2 * eval y band) :
    v ((d.coord s 0)⁻¹ ^ (2 : ℤ) *
      eval (jet a.curve (d.germX s) (d.coord s 2) (d.coord s 3) (constants d s)) band) ≤ 1 := by
  have hc' := a.motion.spinning_chart (u := coeff d s) l.rows.place l.rows.pole
    (J := j) (r := Case.seven.speed) (t := t) l.tilt l.speed
    (by rw [div_eq_inv_mul]; exact l.spin)
  have he := (hc'.top_limit hg).reg l.rows.place
  have hn := l.rows.place.const_eq (show (-2 : ℂ) ≠ 0 by norm_num)
  rw [map_neg,map_ofNat] at hn
  rw [zpow_zero,one_mul,ha,mul_left_comm,map_mul,hn,one_mul] at he
  rw [change_slots (old d s) band_small]
  exact he

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z x p Y : F} {h : Curve F k} {e : ℕ → ℂ}

theorem last_small (l : AtZero v z) {B : Four ℂ} (ha : Proj h v z x B) (hx : v x < v z) :
    B.d = 0 := by
  have hb := (ha.limit l).unique (limit_zero.mpr (hx.trans l.sz)) l.place
  have hh := ha.2
  rw [hb,map_zero,sub_zero] at hh
  have hn := (Quiet.small (h := h) hx).add (hh.scale l.place (-1))
  rw [map_neg,map_one,neg_one_mul,← sub_eq_add_neg,sub_sub_cancel] at hn
  exact l.unique hn

theorem projected {B : Model} {u : ℕ → ℂ} (l : AtZero v k⁻¹)
    (m : Model.Fit h x p Y B u e (Proj h v k⁻¹))
    (hg : Spec.goodRow B.W 4 band = true)
    (hb : v (k⁻¹ ^ (2 : ℤ) * eval (jet h x p Y e) band) ≤ 1) :
    (B.row 4 band).val u = 0 := by
  obtain ⟨A,ha,he⟩ := m.act.extract l.nz m.short m.inputs hg
  rw [Model.row,← he]
  apply last_small l ha
  have hs := smaller hb (show v (k⁻¹ ^ (2 : ℤ)) < v k⁻¹ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,zpow_natCast,map_pow]
    exact l.high)
  rw [mul_right_comm,← zpow_add₀ l.nz] at hs
  exact hs

end
end QS.PressurePlace.LiftJet.Spin.Drop
