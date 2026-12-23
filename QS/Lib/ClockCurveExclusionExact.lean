module

public import QS.Lib.ClockCurveExclusionZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact orders of nonzero oscillator components and of derivatives
at a logarithmic pole of the signed phase. -/

public section

namespace QS.ClockCurve

open Pressure ActiveClock MomentField LaurentSeries TaylorField

variable {v : Place} {x y : Ser} {t : ℚ}

theorem Place.transfer (v : Place) (h : Higher v.o (x-y) t)
    (hy : y ≠ 0) (he : v.o y = t) : x ≠ 0 ∧ v.o x = t := by
  rcases h with hz | ht
  · rw [sub_eq_zero.mp hz]
    exact ⟨hy,he⟩
  simpa only [add_sub_cancel] using v.law.add_exact hy he (OrdGe.of_eq rfl) ht

theorem Place.small.factor (h : v.small (x*y)) : v.small x ∨ v.small y := by
  by_cases hx : x = 0
  · exact Or.inl (Or.inl hx)
  by_cases hy : y = 0
  · exact Or.inr (Or.inl hy)
  have hp := h.resolve_left (mul_ne_zero hx hy)
  rw [v.law.mul _ _ hx hy] at hp
  by_cases ht : 0 < v.o x
  · exact Or.inl (Or.inr ht)
  exact Or.inr (Or.inr (by linarith))

namespace Curve.EndPlace

variable {u : Curve} (w : EndPlace u) {m l : ℕ}

theorem derivative_exact (ha : x ∈ u.E) (hn : x ≠ 0) (ho : w.o x ≠ 0) :
    derivative ℂ x ≠ 0 ∧ w.o (derivative ℂ x) = w.o x := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨a,b,h⟩ := w.log_rule u.Dz (mul_ne_zero Complex.I_ne_zero u.nn)
    u.nz w.pole.ne (u.mem_E.mp ha)
  simpa only [sub_zero] using h.ord_deriv w.law w.triv_real
    (IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)) hn ho

theorem phase_exact (hl : l ≤ 4) (hm : TransportPairs.slot l m) (ha : u.present l m) :
    (u.cosMode l m ≠ 0 ∧ w.o (u.cosMode l m) = m*w.o u.z) ∧
    (u.sinMode l m ≠ 0 ∧ w.o (u.sinMode l m) = m*w.o u.z) := by
  have hn := (u.amp_ne hl hm).mpr ha
  let R := c (2*u.amp l m)*u.z^m
  have hR : R ≠ 0 := mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero two_ne_zero hn))
    (pow_ne_zero _ u.nz)
  have ho : w.o R = m*w.o u.z := by
    unfold R
    have he := mul_ne_zero two_ne_zero hn
    rw [w.law.mul _ _ ((map_ne_zero c).mpr he) (pow_ne_zero _ u.nz), w.trivial _ he,
      zero_add, w.law.pow u.nz]
  have ht : (m:ℚ)*w.o u.z < 0 := mul_neg_of_pos_of_neg
    (Nat.cast_pos.mpr hm.1) w.pole
  have h₀ : u.cosMode l m - c Complex.I*u.sinMode l m ∈ w.reg := by
    rw [u.minus hl hm]
    exact w.reg.mul_mem (w.const _) (w.reg.pow_mem (w.inv_mem w.pole.le) _)
  have hp : u.cosMode l m + c Complex.I*u.sinMode l m = R := u.plus hl hm
  have hx := w.transfer (x := 2*u.cosMode l m) (by
    rw [← hp, show 2*u.cosMode l m - (u.cosMode l m + c Complex.I*u.sinMode l m) =
      u.cosMode l m - c Complex.I*u.sinMode l m by ring]
    exact Higher.of_ge (w.toPlace.mem.mp h₀) ht) hR ho
  have hy := w.transfer (x := (2*c Complex.I)*u.sinMode l m) (by
    rw [← hp, show 2*c Complex.I*u.sinMode l m - (u.cosMode l m + c Complex.I*u.sinMode l m) =
      -(u.cosMode l m - c Complex.I*u.sinMode l m) by ring]
    exact Higher.of_ge (w.toPlace.mem.mp (w.reg.neg_mem h₀)) ht) hR ho
  have hs := mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero)
  obtain ⟨_,h₁⟩ := mul_ne_zero_iff.mp hx.1
  obtain ⟨_,h₂⟩ := mul_ne_zero_iff.mp hy.1
  have h₃ := hx.2
  have h₄ := hy.2
  rw [w.law.mul _ _ two_ne h₁,w.ord_two,zero_add] at h₃
  rw [w.law.mul _ _ hs h₂,w.law.mul _ _ two_ne ((map_ne_zero c).mpr Complex.I_ne_zero),
    w.ord_two,w.trivial _ Complex.I_ne_zero,zero_add,zero_add] at h₄
  exact ⟨⟨h₁,h₃⟩,h₂,h₄⟩

end Curve.EndPlace

end QS.ClockCurve
