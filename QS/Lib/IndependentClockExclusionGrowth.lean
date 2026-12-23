module

public import QS.Lib.IndependentClockExclusionBoost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Order estimates with the improved derivative cost. A strict
estimate here includes all jets with a common positive saving. -/

@[expose] public section

namespace QS.ClockExclusion.Window

open ActiveClock LaurentSeries MomentField TaylorField

noncomputable section

def Small (w : Window) (y : Ser) (A : ℚ) :=
  ∃ e : ℚ, 0 < e ∧ w.Grows y (A-e)

variable {w : Window} {A B C : ℚ} {y z : Ser}

namespace Grows

theorem ge (h : w.Grows y A) : OrdGe w.u.o y (-A) := by simpa using h 0

theorem mono (h : w.Grows y A) (ha : A ≤ B) : w.Grows y B :=
  fun i => (h i).mono (by linarith)

theorem cap (h : w.Grows y A) (L : ℚ) (n : ℕ) : w.Cap L n y A A :=
  ⟨le_rfl,fun i _ => (h i).mono (min_le_left _ _)⟩

theorem of_clock (h : y ∈ w.u.d.pairClockField w.u.s) : w.Grows y 0 :=
  squeeze fun _ _ => Cap.of_clock _ _ _ h

theorem neg (h : w.Grows y A) : w.Grows (-y) A :=
  squeeze fun _ _ => (h.cap _ _).neg

theorem add (h : w.Grows y A) (g : w.Grows z A) : w.Grows (y+z) A :=
  squeeze fun _ _ => (h.cap _ _).add (g.cap _ _)

theorem sub (h : w.Grows y A) (g : w.Grows z A) : w.Grows (y-z) A :=
  squeeze fun _ _ => (h.cap _ _).sub (g.cap _ _)

theorem mul (h : w.Grows y A) (g : w.Grows z B) : w.Grows (y*z) (A+B) :=
  squeeze fun i _ => Cap.mul (mul_nonneg (Nat.cast_nonneg i) w.saving_pos.le)
    (h.cap _ _) (g.cap _ _)

theorem pow (h : w.Grows y A) (j : ℕ) : w.Grows (y^j) (j*A) :=
  squeeze fun i _ => Cap.pow (mul_nonneg (Nat.cast_nonneg i) w.saving_pos.le)
    (h.cap _ _) j

theorem scalar (h : w.Grows y A) (hz : z ∈ w.u.d.pairClockField w.u.s) : w.Grows (z*y) A := by
  simpa only [zero_add] using (of_clock hz).mul h

theorem num (h : w.Grows y A) (m : ℕ) [m.AtLeastTwo] :
    w.Grows ((OfNat.ofNat m:Ser)*y) A := h.scalar (ofNat_mem _ m)

theorem deriv (h : w.Grows y A) : w.Grows (derivative ℂ y) (A+w.s) := by
  intro i
  have hh := h (i+1)
  rw [Function.iterate_succ_apply] at hh
  exact hh.mono (by push_cast; linarith)

theorem small (h : w.Grows y A) (ha : A < B) : w.Small y B :=
  ⟨B-A,sub_pos.mpr ha,h.mono (by linarith)⟩

end Grows

namespace Small

theorem higher (h : w.Small y A) : Higher w.u.o y (-A) := by
  obtain ⟨e,he,h⟩ := h
  exact Higher.of_ge h.ge (by linarith)

theorem weak (h : w.Small y A) : w.Grows y A := by
  obtain ⟨e,he,h⟩ := h
  exact h.mono (by linarith)

theorem mono (h : w.Small y A) (ha : A ≤ B) : w.Small y B := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.mono (by linarith)⟩

theorem neg (h : w.Small y A) : w.Small (-y) A := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.neg⟩

theorem add (h : w.Small y A) (g : w.Small z A) : w.Small (y+z) A := by
  obtain ⟨e,he,h⟩ := h
  obtain ⟨f,hf,g⟩ := g
  exact ⟨min e f,lt_min he hf,(h.mono (by linarith [min_le_left e f])).add
    (g.mono (by linarith [min_le_right e f]))⟩

theorem sub (h : w.Small y A) (g : w.Small z A) : w.Small (y-z) A := by
  rw [sub_eq_add_neg]; exact h.add g.neg

theorem mul (h : w.Small y A) (g : w.Grows z B) : w.Small (y*z) (A+B) := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,(h.mul g).mono (by linarith)⟩

theorem scalar (h : w.Small y A) (hz : z ∈ w.u.d.pairClockField w.u.s) : w.Small (z*y) A := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.scalar hz⟩

theorem num (h : w.Small y A) (m : ℕ) [m.AtLeastTwo] :
    w.Small ((OfNat.ofNat m:Ser)*y) A := h.scalar (ofNat_mem _ m)

theorem deriv (h : w.Small y A) : w.Small (derivative ℂ y) (A+w.s) := by
  obtain ⟨e,he,h⟩ := h
  exact ⟨e,he,h.deriv.mono (by linarith)⟩

theorem zero (w : Window) (A : ℚ) : w.Small 0 A := by
  refine ⟨1,one_pos,fun i => ?_⟩
  rw [Function.iterate_fixed (map_zero (derivative ℂ)) i]
  exact .zero _

theorem exact_false (h : w.Small y A) (hn : y ≠ 0) (he : w.u.o y = -A) : False :=
  he.not_gt (h.higher.resolve_left hn)

end Small

theorem Good.growth (h : w.Good) : w.Grows w.u.x w.s ∧ w.Grows w.u.k 1 ∧
    w.Grows w.u.k⁻¹ (-1) ∧ w.Grows w.u.Y (2+w.m) ∧ w.Grows w.u.Y⁻¹ (-(2+w.m)) :=
  ⟨squeeze (fun j n => (h.gain h.improve j n).x),squeeze (fun j n => (h.gain h.improve j n).k),
    squeeze (fun j n => (h.gain h.improve j n).ki),squeeze (fun j n => (h.gain h.improve j n).y),
    squeeze (fun j n => (h.gain h.improve j n).yi)⟩

theorem Good.W (h : w.Good) : w.Grows w.u.W w.m := by
  rw [Site.W,div_eq_mul_inv,← inv_pow]
  have hn : w.u.n ∈ w.u.d.pairClockField w.u.s := C_mem _ _
  exact ((h.growth.2.2.2.1.scalar hn).mul (h.growth.2.2.1.pow 2)).mono (by push_cast; linarith)

theorem Good.lower (h : w.Good) : w.Grows w.u.lower 0 := by
  rw [Site.lower,← inv_pow]
  have hn : w.u.n ∈ w.u.d.pairClockField w.u.s := C_mem _ _
  exact ((Grows.of_clock (one_mem _)).sub
    ((h.growth.2.2.1.pow 4).mono (by norm_num))).scalar (pow_mem hn 2)

end
end QS.ClockExclusion.Window
