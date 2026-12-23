module

public import QS.Lib.IndependentClockDimensionBoundary
public import QS.Lib.IndependentClockDimensionNormal
import QS.Lib.MomentFieldValuationPole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Test the angular row at a zero of b on its conic. Its five
successive pivots lift to units even in a possibly nonreduced quotient. -/

public section

namespace QS.IndependentClock.Direction

open ActiveClock MomentField MomentField.Puiseux AtPole

variable {K L R : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [CommRing R]
  {o : L → ℚ} {π : R →+* L} {D : Derivation ℤ R R} {t b μ a l c x n i : R}

omit [CharZero L] in
private theorem small_factor (ho : IsOrder o) {u v : L} (h : Higher o (u*v) 0) :
    Higher o u 0 ∨ Higher o v 0 := by
  by_contra h₀
  have h' := not_or.mp h₀
  have hu : u ≠ 0 := fun he => h'.1 (.inl he)
  have hv : v ≠ 0 := fun he => h'.2 (.inl he)
  have hh := h.resolve_left (mul_ne_zero hu hv)
  rw [ho.mul u v hu hv] at hh
  exact (not_lt.mpr (show o u+o v ≤ 0 by
    have h₁ := le_of_not_gt (fun h => h'.1 (.inr h))
    have h₂ := le_of_not_gt (fun h => h'.2 (.inr h))
    linarith)) hh

theorem Boundary.sign (h : Boundary π o) (he : (b+2*t)^2 = 2*(1+t^2))
    (hb : Higher o (π b) 0) : ∃ T : ℚ, T^2 = 1 ∧ Near o (π t) T := by
  have hc := congrArg π he
  simp only [map_add,map_mul,map_pow,map_one,map_ofNat] at hc
  have hf : Higher o ((π b+π t-1)*(π b+π t+1)) 0 := by
    apply Higher.cancel h.order (by norm_num : (2:L) ≠ 0)
      (by simpa using h.rat 2 (by norm_num))
    rw [show (2:L)*((π b+π t-1)*(π b+π t+1)) = π b * π b by linear_combination hc]
    simpa only [zero_add] using hb.mul_ge h.order hb.ge
  rcases small_factor h.order hf with hm|hp
  · refine ⟨1,one_pow _,?_⟩
    unfold Near
    rw [Rat.cast_one,show π t-1 = (π b+π t-1)-π b by ring]
    exact hm.sub h.order hb
  refine ⟨-1,by norm_num,?_⟩
  unfold Near
  rw [Rat.cast_neg,Rat.cast_one,show π t- -1 = (π b+π t+1)-π b by ring]
  exact hp.sub h.order hb

theorem Boundary.jets (h : Boundary π o) {T : ℚ} (ht : Near o (π t) T)
    (hb : Near o (π b) 0) (dt : D t = (1+t^2)*b) (db : D b = (-2+t*b)*b) :
    Test π D o t T ∧ Test π D o b 0 := by
  have hh : ∀ j, Jet π D o j t T ∧ Jet π D o j b 0 := by
    intro j
    induction j with
    | zero => exact ⟨ht,hb⟩
    | succ j ih =>
      have h₁ : Jet π D o j 1 1 := fixed (by rw [map_one]; exact Near.one o) (Derivation.map_one_eq_zero D) j
      have h₂ : Jet π D o j 2 2 := (h.probe D).num 2 j
      refine ⟨⟨ht,?_⟩,⟨hb,?_⟩⟩
      · rw [dt,sq]
        simpa only [mul_zero] using h.mul (h.add h₁ (h.mul ih.1 ih.1)) ih.2
      rw [db]
      simpa only [mul_zero] using h.mul (h.add (h.neg h₂) (h.mul ih.1 ih.2)) ih.2
  exact ⟨fun j => (hh j).1,fun j => (hh j).2⟩

theorem Normal.angular_rank [Algebra K L] (q : Normal D t b μ a l c x n i)
    (hu : ∀ z, π z ≠ 0 → IsUnit z) (ht : Transcendental K (π b)) :
    n = 0 ∧ x = 0 ∧ (i = 0 → a = 0 ∧ l = 0 ∧ c = 0) := by
  have hv : Transcendental K (π b)⁻¹ := fun h => ht (IsAlgebraic.inv_iff.mp h)
  obtain ⟨o,ho,hc,hb'⟩ := exists_isOrder_pole hv
  have hn : π b ≠ 0 := ht.ne_zero
  have hh : Boundary π o := by
    refine ⟨ho,?_,hu⟩
    intro r hr
    rw [← map_ratCast (algebraMap K L)]
    exact hc _ (Rat.cast_ne_zero.mpr hr)
  have hz : Higher o (π b) 0 := by
    rw [ho.inv hn] at hb'
    exact Or.inr (by linarith)
  obtain ⟨T,hT,hT'⟩ := hh.sign q.conic hz
  obtain ⟨hu₁,hu₂⟩ := hh.jets hT' (Near.small.mpr hz) q.dt q.db
  have p := hh.probe D
  obtain ⟨hq,hl,ha,hx,hm⟩ := q.vanish_all p hT hu₁ hu₂
  have h₄ := p.unit (p.num 4) (by norm_num)
  have hb := h₄.mul (hu b hn)
  have nc := hb.mul_right_eq_zero.mp hm
  rw [nc,mul_zero,sub_zero] at hx
  have xc := hb.mul_right_eq_zero.mp hx
  refine ⟨nc,xc,fun hi => ?_⟩
  simp only [nc,xc,hi,mul_zero,add_zero,sub_zero] at hq hl ha
  exact ⟨h₄.mul_right_eq_zero.mp ha,h₄.mul_right_eq_zero.mp hl,h₄.mul_right_eq_zero.mp hq⟩

end QS.IndependentClock.Direction
