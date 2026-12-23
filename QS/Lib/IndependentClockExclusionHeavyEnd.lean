module

public import QS.Lib.IndependentClockExclusionHeavyScaled
public import QS.Lib.IndependentClockExclusionSpinEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Specialize the integer equations at generic clock, before any
choice of clock endpoint. -/

public section

namespace QS.ClockExclusion

open ActiveClock LaurentSeries MomentField

theorem Spin.no_lift {A K : Type*} [CommRing A] [Field K] [CharZero K]
    (ρ : A →+* K) (d : A → A) (D : Derivation ℤ K K) (hD : ∀ a, D (ρ a) = ρ (d a))
    (x v h z : A)
    (ht : ρ (d x-(x^2-1+2*z)) = 0)
    (hs : ρ (d z-(h-2*v+2*x)*z) = 0)
    (hr : ρ (4*d h-(2*v*x+8*v*h+2*x*h-8*h^2+6*z+1)) = 0)
    (hm : ρ (8*d v-(32*v^2-20*v*x-48*v*h-21*x^2-26*x*h+64*h^2+2)) = 0)
    (hc : ρ (13*h*x+5*x^2+10*z-1) = 0) : False := by
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,← hD] at ht hs hr hm hc
  apply Spin.Flow.impossible (D := D) (x := ρ x) (v := ρ v) (h := ρ h) (z := ρ z)
  refine ⟨sub_eq_zero.mp ht,sub_eq_zero.mp hs,?_,?_,hc⟩
  · linear_combination hr/4
  linear_combination hm/8

namespace Site

variable {u : Site} {b : ℚ}

theorem state_k (u : Site) : u.k ∈ u.E := u.finite.choose Torsion.mem_over

theorem Heavy.impossible (h : u.Heavy b) : False := by
  let := u.residue_char
  let r := true
  have hv : OrdGe u.o u.p 0 := by
    simpa only [P,sub_add_cancel] using u.ho.ge_add h.speed h.tilt
  have hh : OrdGe u.o u.h 0 :=
    (u.ho.ge_div (h.loss _ u.ym _ (.of_eq h.spinOrd)) h.spinNe).mono
      (by rw [h.spinOrd]; linarith)
  have hz : OrdGe u.o u.W 0 := .inr (by rw [u.w_ord h.spinNe,h.spinOrd]; linarith [h.upper])
  have aux {a : Ser} (ha : OrdGe u.o a 0) : OrdGe u.o (a/u.rate r) 0 :=
    (u.ho.ge_div ha (u.rate_ne r)).mono (by rw [u.rate_ord]; simp)
  have hn : u.rate r ∈ u.E := C_mem _ _
  have hw : u.W ∈ u.E := div_mem (mul_mem (C_mem _ u.N) u.ym) (pow_mem u.state_k 2)
  let x := u.lift (u.X r) (div_mem u.xm hn) (aux h.tilt)
  let v := u.lift (u.U r) (div_mem u.pm hn) (aux hv)
  let y := u.lift (u.logSpin r) (div_mem (div_mem (u.regular _ u.ym) u.ym) hn) (aux hh)
  let z := u.lift (u.forcing r) (div_mem hw (pow_mem hn 2))
    ((u.ho.ge_div hz (pow_ne_zero 2 (u.rate_ne r))).mono
      (by rw [u.ho.pow (u.rate_ne r),u.rate_ord]; norm_num))
  obtain ⟨D,hD⟩ := h.toSlow.residueD r
  apply Spin.no_lift u.red (h.toSlow.diff r) D hD x v y z
  all_goals
    rw [u.red_zero]
    simp only [map_sub,map_add,map_mul,map_pow,map_one,map_ofNat,h.toSlow.diff_val,
      show u.germ x = u.X r from rfl,show u.germ v = u.U r from rfl,
      show u.germ y = u.logSpin r from rfl,show u.germ z = u.forcing r from rfl]
  · exact u.scaled_X r
  · exact .inl (sub_eq_zero.mpr (u.scaled_W r h.spinNe))
  · exact h.scaled_q r
  · exact h.scaled_m r
  exact h.scaled_c r

theorem slow_spin (h : u.Slow) : OrdGe u.o u.Y (-1) := by
  by_contra hn
  have hy := mt Or.inl hn
  have hu := lt_of_not_ge (mt Or.inr hn)
  have hb := h.spin.resolve_left hy
  exact Heavy.impossible (u := u) (b := -u.o u.Y) ⟨h,by linarith,by linarith,hy,(neg_neg _).symm⟩

end Site
end QS.ClockExclusion
