module

public import QS.Lib.ClockEndBalanceSteepEnd
public import QS.Lib.ClockCurveExclusionLeadingEnd
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Residue calculus for jets divided by powers of k. Keep the
clock orientation independent of the limiting sign of the tilt. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries TaylorField IntermediateField
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {a b : ℂ} {x : Ser}

namespace AtValue

theorem sub {y : Ser} (hx : AtValue w x a) (hy : AtValue w y b) :
    AtValue w (x-y) (a-b) := by
  unfold AtValue at *
  convert hx.sub hy using 1
  rw [map_sub]
  ring

theorem unique (hx : AtValue w x a) (hy : AtValue w x b) : a = b := by
  have h := hy.sub hx
  rw [AtValue,sub_self,zero_sub,← map_neg,neg_sub] at h
  exact sub_eq_zero.mp (Place.small.const_zero h)

theorem scaled_D (m : ℕ) (h : AtValue w (x/u.k^m) a) (he : x ∈ u.E) :
    AtValue w (derivative ℂ x/u.k^m) (m*(EndPlace.rate u (w.index u.k))*a) := by
  have hd := h.D (div_mem he (pow_mem u.state.1 _))
  have hp : AtValue w u.P (EndPlace.rate u (w.index u.k)) := w.speed_near
  convert hd.add (((fixed w (m:ℂ)).mul hp).mul h) using 1
  · cases m with
    | zero =>
      simp only [pow_zero,div_one,Nat.cast_zero,map_zero,zero_mul,add_zero]
    | succ m =>
      rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv (pow_ne_zero _ u.nk),
        derivative_pow,P,map_natCast,Nat.cast_succ,pow_succ]
      have hn := u.nk
      field_simp
      ring
  · rw [zero_add]

theorem scaled_iter (m j : ℕ) (h : AtValue w (x/u.k^m) a) (he : x ∈ u.E) :
    AtValue w ((derivative ℂ)^[j] x/u.k^m) ((m*EndPlace.rate u (w.index u.k))^j*a) := by
  induction j with
  | zero => rwa [Function.iterate_zero_apply,pow_zero,one_mul]
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.scaled_D m (Expansion.mem_iter he _)

theorem constant_iter (j : ℕ) (h : AtValue w x a) (he : x ∈ u.E) :
    AtValue w ((derivative ℂ)^[j] x) (if j = 0 then a else 0) := by
  cases j with
  | zero => exact h
  | succ j =>
    rw [Function.iterate_succ_apply',ite_eq_right (Nat.succ_ne_zero _)]
    have hx : AtValue w (x/u.k^0) a := by simpa using h
    have hi := hx.scaled_iter 0 j he
    rw [pow_zero,div_one] at hi
    exact hi.D (Expansion.mem_iter he _)

end AtValue

namespace EndPlace

variable (v : EndPlace u)

theorem regular_value (he : x ∈ u.E) (hx : x ∈ v.reg) : ∃ a, AtValue v x a :=
  v.residue (u.mem_E.mp he) hx u.nz v.pole.ne

theorem nonzero_value (he : x ∈ u.E) (hn : x ≠ 0) (ho : v.o x = 0) :
    ∃ a, a ≠ 0 ∧ AtValue v x a := by
  obtain ⟨a,h⟩ := v.regular_value he (Or.inr ho.ge)
  refine ⟨a,?_,h⟩
  intro ha
  rw [AtValue,ha,map_zero,sub_zero] at h
  exact ho.not_gt (h.resolve_left hn)

theorem polarized {j m d : ℕ} (hk : v.o u.k < 0) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (h : AtValue v (u.cosMode j m/u.k^d) a) :
    AtValue v (u.sinMode j m/u.k^d) (-Complex.I*a) := by
  have hg : v.small ((u.cosMode j m-c Complex.I*u.sinMode j m)/u.k^d) := by
    rw [u.minus hj hm]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
    rw [pow_succ,div_eq_mul_inv,← inv_pow]
    convert (v.small_inv v.pole).mul (v.reg.mul_mem (v.const (2*conj (u.amp j (i+1))))
      (v.reg.mul_mem (v.reg.pow_mem (v.inv_mem v.pole.le) i)
        (v.reg.pow_mem (v.inv_mem hk.le) d))) using 1
    ring
  unfold AtValue at *
  convert (hg.sub h).mul (v.const Complex.I) using 1
  rw [map_mul,map_neg]
  have hn := pow_ne_zero d u.nk
  field_simp
  linear_combination u.sinMode j m*ci_sq

theorem mode_value {j m d : ℕ} (hk : v.o u.k < 0) (hj : j ≤ 4)
    (hm : TransportPairs.slot j m) (h : u.cosMode j m/u.k^d ∈ v.reg) :
    ∃ a, AtValue v (u.cosMode j m/u.k^d) a ∧ AtValue v (u.sinMode j m/u.k^d) (-Complex.I*a) ∧
      (a ≠ 0 → d*v.index u.k = m) ∧ (a = 0 → d*v.index u.k = m → ¬u.present j m) := by
  obtain ⟨a,ha⟩ := v.regular_value (div_mem (u.modes hj hm).1 (pow_mem u.state.1 _)) h
  refine ⟨a,ha,v.polarized hk hj hm ha,?_,?_⟩
  · intro hne
    obtain ⟨hn,ho⟩ := Place.small.unit ha hne
    have hp : u.present j m := by
      by_contra hab
      obtain ⟨hc,_⟩ := inactive_zero u.hr u.hs hj hm hab
      exact hn (by rw [cosMode,hc,zero_div])
    obtain ⟨hx,he⟩ := (v.phase_exact hj hm hp).1
    rw [v.law.div hx (pow_ne_zero _ u.nk),he,v.law.pow u.nk] at ho
    rw [index,← mul_div_assoc,div_eq_iff v.pole.ne]
    exact (sub_eq_zero.mp ho).symm
  · intro haz he hp
    rw [AtValue,haz,map_zero,sub_zero] at ha
    obtain ⟨hx,hh⟩ := (v.phase_exact hj hm hp).1
    have ho := ha.resolve_left (div_ne_zero hx (pow_ne_zero d u.nk))
    rw [index,← mul_div_assoc,div_eq_iff v.pole.ne] at he
    rw [v.law.div hx (pow_ne_zero _ u.nk),hh,v.law.pow u.nk,he,sub_self] at ho
    exact lt_irrefl _ ho

end EndPlace

end QS.ClockCurve.Curve
