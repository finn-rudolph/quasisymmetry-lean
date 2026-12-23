module

public import QS.Lib.ClockCurveExclusionExact
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Leading logarithmic derivative and nonresonant scalar equations.
Use the finite differential field of a single unknown together with z.
No common choice of a root of the phase is required. -/

@[expose] public section

namespace QS.ClockCurve.Curve.EndPlace

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField

noncomputable section

variable {u : Curve} (w : EndPlace u) {a b t : Ser}

def index (a : Ser) : ℚ := w.o a/w.o u.z

def rate (u : Curve) (x : ℚ) : ℂ := Complex.I*u.n*x

theorem positive (h : w.o a < 0) : 0 < w.index a :=
  div_pos_of_neg_of_neg h w.pole

theorem log_near (ha : a ∈ u.E) (hn : a ≠ 0) :
    w.small (derivative ℂ a/a - c (rate u (w.index a))) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨b,s,h⟩ := w.log_rule u.Dz (mul_ne_zero Complex.I_ne_zero u.nn)
    u.nz w.pole.ne (u.mem_E.mp ha)
  have hl {x : Ser} (hx : x ∈ hull u.z a) (hn' : x ≠ 0) :
      w.small (derivative ℂ x/x - (w.o x:Ser)*b) := by
    have hh := h.rule x hx hn'
    have he : derivative ℂ x/x - (w.o x:Ser)*b =
        (derivative ℂ x-(w.o x:Ser)*b*x)/x := by
      field_simp
    rw [he]
    rcases hh with he | he
    · rw [he,zero_div]; exact Or.inl rfl
    by_cases hz : derivative ℂ x-(w.o x:Ser)*b*x = 0
    · rw [hz,zero_div]; exact Or.inl rfl
    exact Or.inr (by rw [w.law.div hz hn']; linarith [h.sigma_pos])
  have hy := hl (subset_adjoin _ _ (Set.mem_insert _ _)) hn
  have hz := hl (subset_adjoin _ _ (by simp)) u.nz
  rw [u.Dz,mul_div_cancel_right₀ _ u.nz] at hz
  convert hy.sub (hz.mul (w.const (w.index a))) using 1
  have hv : (w.o u.z:Ser) ≠ 0 := Rat.cast_ne_zero.mpr w.pole.ne
  rw [rate,index,map_mul c (Complex.I*u.n),map_ratCast,Rat.cast_div]
  field_simp
  ring

theorem speed_near : w.small (u.P - c (rate u (w.index u.k))) :=
  w.log_near u.state.1 u.nk

theorem no_resonance {s : ℚ} (hs : s ≤ 0) (ha : a ∈ u.E)
    (hb : w.small (b-c (rate u s))) (ht : derivative ℂ a-b*a ∈ w.reg) :
    a ∈ w.reg := by
  by_cases hn : a = 0
  · exact Or.inl hn
  refine Or.inr (le_of_not_gt fun hp => ?_)
  have he := (w.small_inv hp).mul ht
  have hi := ((w.log_near ha hn).sub he).sub hb
  have hh : w.small (c (rate u s-rate u (w.index a))) := by
    convert hi using 1
    rw [map_sub]
    field_simp
    ring
  have hx := mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn) (sub_eq_zero.mp hh.const_zero)
  have eq : s = w.index a := by exact_mod_cast hx
  exact (not_le_of_gt (w.positive hp)) (eq ▸ hs)

end

end QS.ClockCurve.Curve.EndPlace
