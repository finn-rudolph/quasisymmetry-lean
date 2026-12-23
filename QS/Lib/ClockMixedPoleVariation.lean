module

public import QS.Lib.ClockMixedPoleGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The first nonintegral power has no x component by Riccati.
Use z/k as the fourth variable, so both phases of an oscillator are
products of regular functions. Adapted from ClockCurveExclusionFractionModes. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Gap

open ActiveClock TaylorField IntermediateField LaurentSeries
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {w : EndPlace u} {f : Gap w}
  {a b d t z : ℂ} {x : Ser}

theorem Has.inv_k (hz : f.Has (u.z/u.k) z d) : f.Has u.k⁻¹ 0 0 := by
  have he := f.phase.mul hz
  simpa only [q,← mul_div_assoc,inv_mul_cancel₀ u.nz,one_div,zero_mul,add_zero] using he

theorem Has.exp (h : f.Has x a b) (m : ℕ) :
    ∃ r, f.Has (x^m) (a^m) r := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [pow_zero,map_one] using f.const 1
  | succ m ih =>
    obtain ⟨d,hd⟩ := ih
    rw [pow_succ,pow_succ]
    exact ⟨_,hd.mul h⟩

theorem Has.kill (h : f.Has x 0 0) (m : ℕ) :
    f.Has (x^(m+1)) 0 0 := by
  obtain ⟨r,hr⟩ := h.exp m
  rw [pow_succ']
  simpa only [zero_mul,add_zero] using h.mul hr

theorem Has.tilt (hx : f.Has u.x (-Complex.I*u.n) a) (hy : f.Has (u.Y/u.k) t b)
    (hz : f.Has (u.z/u.k) z d) : a = 0 := by
  have hh := hx.D u.state.2.2.2.1

  have h₁ := (hx.mul hx).add (((f.const u.n).mul (f.const u.n)).add
    (((f.const (-u.n^2))).mul (hz.inv_k.kill 3)))
  have hsum := h₁.add (((f.const (2*u.n)).mul hy).mul hz.inv_k)
  have he : f.Has (derivative ℂ u.x) 0 (2*(-Complex.I*u.n)*a) := by
    convert hsum using 1
    · rw [u.Dx,K]
      norm_num only [map_neg,map_pow,map_mul,map_ofNat,inv_pow,Nat.reduceAdd]
      have hk := u.nk
      field_simp
      ring
    · linear_combination -u.n^2*Complex.I_sq
    · ring

  have hs : (f.order:ℂ)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast f.off 2)
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn) hs)
  have heq := hh.unique he
  unfold speed at heq
  linear_combination heq

theorem Has.next (h : f.Has (x/u.k) t b) (hx : x ∈ u.E)
    (hp : f.Has u.P (Complex.I*u.n) a) :
    f.Has (derivative ℂ x/u.k) (Complex.I*u.n*t)
      ((Complex.I*u.n+f.speed)*b+a*t) := by
  convert (h.D (div_mem hx u.state.1)).add (hp.mul h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  all_goals ring

theorem Has.z_zero (hp : f.Has u.P (Complex.I*u.n) a)
    (hz : f.Has (u.z/u.k) z d) (ha : a = 0) : d = 0 := by
  have he := hz.next u.E_z hp
  rw [u.Dz,mul_div_assoc] at he
  have hh := he.unique ((f.const (Complex.I*u.n)).mul hz)
  rw [ha] at hh
  have hs : f.speed ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn)
      (Rat.cast_ne_zero.mpr (show f.order ≠ 0 by simpa using f.off 0))
  apply mul_left_cancel₀ hs
  linear_combination hh

theorem Has.p_zero (hp : f.Has u.P (Complex.I*u.n) a) (h : f.Has u.x (-Complex.I*u.n) 0) :
    f.Has u.p 0 a := by
  rw [u.pn]
  convert hp.add h using 1 <;> ring

theorem Has.p_iter (hp : f.Has u.P (Complex.I*u.n) a) (h : f.Has u.x (-Complex.I*u.n) 0)
    (m : ℕ) : f.Has ((derivative ℂ)^[m] u.p) 0 (f.speed^m*a) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact hp.p_zero h
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.D (Expansion.mem_iter u.state.2.2.2.2.1 n)

theorem Has.y_iter (hp : f.Has u.P (Complex.I*u.n) a) (hy : f.Has (u.Y/u.k) t b)
    (m : ℕ) : f.Has ((derivative ℂ)^[m] u.Y/u.k) ((Complex.I*u.n)^m*t)
      (Fraction.response (Complex.I*u.n) f.speed t a b m) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply',Fraction.response,pow_succ',mul_assoc]
    exact ih.next (Expansion.mem_iter u.state.2.2.2.2.2 n) hp

variable {l m : ℕ}

theorem Has.lower_mode (h : f.Has (u.z/u.k) z a)
    (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    f.Has ((u.cosMode l m-c Complex.I*u.sinMode l m)/u.k^m) 0 0 := by
  rw [u.minus hl hm]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
  have hw : f.Has (q u*u.k⁻¹) 0 0 := by simpa only [zero_mul,add_zero] using f.phase.mul h.inv_k
  have he := (f.const (2*conj (u.amp l (j+1)))).mul (hw.kill j)
  simp only [q,mul_zero,add_zero,← div_eq_mul_inv] at he
  convert he using 1
  rw [div_pow, inv_pow, mul_div_assoc]

theorem Has.modes {a : ℂ} (h : f.Has (u.z/u.k) z a)
    (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    ∃ d, f.Has (u.cosMode l m/u.k^m) (u.amp l m*z^m) d ∧
      f.Has (u.sinMode l m/u.k^m) (-Complex.I*(u.amp l m*z^m)) (-Complex.I*d) := by
  obtain ⟨b,hb⟩ := h.exp m
  have he := (f.const (2*u.amp l m)).mul hb
  rw [div_pow,← mul_div_assoc,← u.plus hl hm] at he
  have hd := h.lower_mode hl hm
  have hc := (f.const (1/2)).mul (he.add hd)
  have hs := (f.const (-Complex.I/2)).mul
    (he.add ((f.const (-1)).mul hd))
  have h₂ := two_ne
  refine ⟨u.amp l m*b,?_,?_⟩
  · convert hc using 1
    · rw [map_div₀,map_one,map_ofNat]
      field_simp
      ring
    all_goals ring
  · convert hs using 1
    · rw [map_div₀,map_neg,map_ofNat,map_neg,map_one]
      have hk' := pow_ne_zero m u.nk
      field_simp
      linear_combination 2*u.sinMode l m*ci_sq
    all_goals ring

def window (hi : f.Has u.k⁻¹ 0 0) : Slice.Window u where
  base := w
  keep := false
  rel := f.Has
  const := f.const
  add := Has.add
  mul _ h g := h.mul g
  step _ h := by simpa using h.mul hi
  coeffs _ h := h.coeffs

end

end QS.ClockCurve.Curve.Mixed.Gap
