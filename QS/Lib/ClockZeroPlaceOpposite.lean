module

public import QS.Lib.ClockZeroPlaceQuiet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Opposite shift

Write m = -ord p / ord k. Differentiating a shifted pole with
K/t tending to -2 j n gives m times its amplitude equal to four
times that of p. In the last comparison we normalize p to m j n
so the shifted amplitude is simply 4 j n.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace.Opposite

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

noncomputable section

variable {u : Curve} {v : Place} {j x b : ℂ} {r : Ser}

def exponent (u : Curve) (v : Place) := v.o u.p⁻¹ / v.o u.k

variable (h : Opposite u v j)
include h

theorem sign : j^2 = -1 := by simpa using h.quiet.sign
theorem np : u.p ≠ 0 := (UnitPlace.pole h.pole).1
theorem pos : 0 < v.o u.p⁻¹ := ord_pos (inv_ne_zero h.np) (inv_small h.pole)
theorem upper : v.o u.p⁻¹ < 2*v.o u.k := by
  have hh := ord_add h.np u.nK h.quiet.p
  rw [ord_K] at hh
  rw [v.law.inv h.np]
  linarith

theorem speed (w : Local u v) (ho : w.θ ≤ v.o u.K) :
    v.o u.K = w.θ ∧ At v (u.K/w.t) (2*(-(j*u.n))) := by
  simpa only [neg_mul] using h.quiet.speed w ho

theorem ratio (w : Local u v) (ho : w.θ ≤ v.o u.K)
    (hs : v.small r) (ht : At v (u.shift (-j)*r) x) (hp : At v (u.p*r) b) :
    (↑(v.o r/v.o u.k) : ℂ)*x = 4*b := by
  obtain ⟨hk,hd⟩ := h.speed w ho
  have hD := w.step (mem_shift u (-j)) ht hd (d := ↑(v.o r/w.θ)) (by
    intro hn _
    rw [UnitPlace.Chart.wt,(unit_scaled ht hn).2,neg_div,neg_neg])
  have hq : PhaseTest.q u j ∈ v.reg := by
    simpa only [div_mul_cancel₀ _ u.nK] using v.reg.mul_mem h.bound w.sK.regular
  have hg : At v (PhaseTest.q u (-j)*r) (2*b) := by
    have he : PhaseTest.q u (-j) = 2*u.p - PhaseTest.q u j := by
      rw [PhaseTest.q,PhaseTest.q,map_neg]
      ring
    rw [he,sub_mul,mul_assoc]
    simpa only [sub_zero] using ((scalar2 v).mul hp).sub (reg_scale hq hs)
  have hl := times_right ht (shift_small h.quiet.tilt)
  have hl' := times_right (At.fixed v u.n).sq (hs.mul w.sK.regular)
  have hv : At v (derivative ℂ (u.shift (-j)) * (r*u.K)) (2*(-j)*u.n*(2*b)) := by
    convert (hl.add hl').add ((((scalar2 v).mul (At.fixed v (-j))).mul (At.fixed v u.n)).mul hg)
      using 1
    · rw [u.shifted_rate h.quiet.sign]
      unfold PhaseTest.q
      have hk' := u.nK
      field_simp
    ring
  have he := hD.eq hv
  have he' : (↑(v.o r/v.o u.k):ℂ) = 2*(↑(v.o r/w.θ):ℂ) := by
    rw [← hk,ord_K]
    push_cast
    have hn : (v.o u.k:ℂ) ≠ 0 := by exact_mod_cast w.hk.ne'
    field_simp
  rw [he']
  apply mul_left_cancel₀ (mul_ne_zero (sign_ne h.sign) u.nn)
  linear_combination -he

theorem shifted_reg (w : Local u v) (ho : w.θ ≤ v.o u.K) :
    u.shift (-j)*u.p⁻¹ ∈ v.reg := by
  by_contra hp
  obtain ⟨hn,hp'⟩ := UnitPlace.pole hp
  have hx := (mul_ne_zero_iff.mp hn).1
  rw [v.law.mul _ _ hx (inv_ne_zero h.np)] at hp'
  have hs : v.small (u.shift (-j))⁻¹ := v.small_inv (by linarith [h.pos])
  have hh : v.small (u.p * (u.shift (-j))⁻¹) :=
    order_prod h.np (inv_ne_zero hx) (by rw [v.law.inv hx]; rw [v.law.inv h.np] at hp'; linarith)
  have he := h.ratio w ho hs (at_self v hx) (At.zero.mpr hh)
  rw [mul_one,mul_zero] at he
  have hg := div_pos (ord_pos (inv_ne_zero hx) hs) w.hk
  exact hg.ne' (by exact_mod_cast he)

theorem normalized (w : Local u v) (ho : w.θ ≤ v.o u.K) (hb : b ≠ 0) :
    ∃ r : Ser, r ≠ 0 ∧ r ∈ u.E ∧ v.o r = v.o u.p⁻¹ ∧ At v (u.p*r) b ∧
      At v (u.shift (-j)*r) (4*b/(exponent u v : ℂ)) := by
  let r := u.p⁻¹*c b
  have hc := (At.fixed v b).unit hb
  have hn : r ≠ 0 := mul_ne_zero (inv_ne_zero h.np) hc.1
  have hh : v.o r = v.o u.p⁻¹ := by unfold r; rw [v.law.mul _ _ (inv_ne_zero h.np)
    hc.1,hc.2,add_zero]
  have hr : r ∈ u.E := mul_mem (inv_mem (mem_p u)) (memC u _)
  have hp : At v (u.p*r) b := by
    rw [show u.p*r = c b by rw [← mul_assoc,mul_inv_cancel₀ h.np,one_mul]]
    exact At.fixed _ _
  have hx : u.shift (-j)*r ∈ v.reg := by
    rw [← mul_assoc]
    exact v.reg.mul_mem (h.shifted_reg w ho) (v.const _)
  obtain ⟨x,ht⟩ := w.residue (mul_mem (mem_shift u _) hr) hx
  have he := h.ratio w ho (Or.inr (by rw [hh]; exact h.pos)) ht hp
  rw [hh,mul_comm] at he
  have h0 : (exponent u v:ℂ) ≠ 0 := by exact_mod_cast (div_pos h.pos w.hk).ne'
  exact ⟨r,hn,hr,hh,hp,by rw [← (eq_div_iff h0).mpr he]; exact ht⟩

end

end QS.ClockCurve.Curve.ZeroPlace.Opposite
