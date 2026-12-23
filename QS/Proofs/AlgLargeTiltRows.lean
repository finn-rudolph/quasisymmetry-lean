module

public import QS.Proofs.AlgLargeTiltRowsCheck
public import QS.Lib.LargeTiltRows
import Mathlib.Tactic.Ring

/-! The state `Conic20.state` of `ParticularAlgebraicity` has the two unit pairs and the
norm guard. Its lower modes vanish by particularity through order two. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure ActiveClock ActiveClock.Packed LargeTilt.Rows

noncomputable section

namespace TiltRows

variable {F : Type} [Field F] {x : ℕ → F} {δ : Derivation ℤ F F}

theorem first (o : Conic20.Orbit20 x δ) : Gives x input.A (δ (x 40)) := by
  have ha : Gives x ActiveClock.Polar.L (x 44) := fun _ => o.identities.rad
  intro ho
  refine (ha.add ((num x (-2)).mul (var x 40).square) ho).trans ?_
  rw [o.da]
  push_cast
  ring

theorem turn (o : Conic20.Orbit20 x δ) : Gives x input.B (δ (x 42)) := by
  have hb : Gives x Conic20.fullB (x 45) := fun _ => o.identities.spin
  intro ho
  refine (hb.add ((num x (-4)).mul ((var x 40).mul (var x 42))) ho).trans ?_
  rw [o.dh]
  push_cast
  ring

theorem scalar (m : Conic20.Identities x) : Gives x input.M 0 := by
  have hm : Gives x Conic20.fullM 0 := fun _ => m.row
  have hs : ∀ c ∈ ([(46,ActiveClock.Polar.DL),(45,Conic20.fullB),(44,ActiveClock.Polar.L)] :
      List (ℕ × Packed)), Gives x c.2 (x c.1) := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false]
    rintro _ (rfl|rfl|rfl)
    · exact fun _ => m.tan
    · exact fun _ => m.spin
    · exact fun _ => m.rad
  intro ho
  exact ((nat 32).mul ((var x 0).square.mul ((var x 43).mul (substitute hm hs))) ho).trans
    (by rw [mul_zero,mul_zero,mul_zero])

theorem curvature (o : Conic20.Orbit20 x δ) :
    δ (x 0^2) = 2*x 0^2*(x 5-x 4) := by
  rw [pow_two,δ.leibniz,o.model.d_k,smul_eq_mul]
  ring

theorem rate (o : Conic20.Orbit20 x δ) :
    δ (x 4) = x 4^2+2*val x (v 2)*x 12*x 1^2+val x (Packed.sq (v 2))-(val x (v 2)*x 1^2)^2 := by
  rw [o.model.d_x,at_var,(var x 2).square (by decide +kernel)]
  ring

variable {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s)

private theorem fixed_eq {j : ℕ} (hj : j ∈ fixed) : Conic20.state h j = lift d s j := by
  have hh : ∀ j ∈ fixed, j ∈ Symbols.slots ∧ j < 40 := by decide
  obtain ⟨hl,hu⟩ := hh _ hj
  rw [lift_spec h.regular h.center h.particular _ hl]
  unfold Conic20.state ActiveClock.Polar.phasePoint
  split <;> first | rfl | omega

theorem fixed_input : LargeTilt.Rows.Fixed (Conic20.state h) := by
  intro j hj
  rw [fixed_eq h hj]
  simp only [fixed,List.mem_cons,List.mem_nil_iff,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨(d.profiles.n : ℂ),rfl⟩
  all_goals exact ⟨constants d s _,rfl⟩

theorem modes : ∀ j ∈ [19,20,21,22], Conic20.state h j = 0 := by
  have hm := h.particular 1 1 (by decide) ⟨by decide,by decide,rfl⟩ s h.center
  have hn := h.particular 2 2 (by decide) ⟨by decide,by decide,rfl⟩ s h.center
  simp only [List.mem_cons,List.mem_nil_iff,or_false]
  rintro _ (rfl|rfl|rfl|rfl)
  all_goals rw [fixed_eq h (by decide)]
  · change algebraMap ℂ Germ (d.modes.a 1 1 s : ℂ) = _
    rw [hm.1,Complex.ofReal_zero,map_zero]
  · change algebraMap ℂ Germ (d.modes.b 1 1 s : ℂ) = _
    rw [hm.2,Complex.ofReal_zero,map_zero]
  · change algebraMap ℂ Germ (d.modes.a 2 2 s : ℂ) = _
    rw [hn.1,Complex.ofReal_zero,map_zero]
  · change algebraMap ℂ Germ (d.modes.b 2 2 s : ℂ) = _
    rw [hn.2,Complex.ofReal_zero,map_zero]

theorem data (hx : (polar h).X ≠ 0) : Data input (Conic20.state h) pathD := by
  have o := Conic20.orbit h
  exact ⟨hx,o.identities.curv,o.model.guard_nu,o.guard,modes h,fixed_input h,curvature o,rate o,
    o.dp,o.dy,o.dw,first o,turn o,scalar o.identities⟩

end TiltRows

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem largeTiltReady (h : Chart d J s) (hx : (polar h).X ≠ 0) :
    let w := polar h
    QS.LargeTilt.Prepared (QS.LargeTilt.chart w.X w.p w.T w.α w.β
      (LaurentSeries.derivative ℂ w.β) (w.k^2) w.G) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hp := (TiltRows.data h hx).prepared (tested TiltRows.verified)
  unfold frame at hp
  rw [Conic20.state_norm h] at hp
  exact hp

end
end QS.ParticularAlg.Fast.Branch
