module

public import QS.Lib.ClockCurveExclusionResidualTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! First-variation data for the normalized pressure jets. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t r L : ℂ} {f : Fraction w}

theorem Expansion.eq_ord (h : Expansion w r L t) (ht : t ≠ 0) (hr : r ≠ 0) :
    w.o u.k = w.o u.z := by
  have hn := div_ne_zero (neg_ne_zero.mpr u.nn) (mul_ne_zero ht hr)
  have hh := (((h.z_jet ht hr).first h.hk).unit hn).2
  rw [w.law.div u.nz u.nk] at hh
  exact (sub_eq_zero.mp hh).symm

namespace Fraction

theorem invisible (f : Fraction w) {x : Ser} {a b : ℂ}
    (h : (x-c a-c b/u.k)*u.k^2 ∈ w.reg) : f.Has x a 0 := by
  apply f.raw (b := b)
  rw [map_zero,sub_zero]
  convert f.short.mul h using 1
  rw [inv_pow]
  have hn := u.nk
  field_simp

theorem tilt (f : Fraction w) (h : Expansion w r L t) :
    f.Has u.x (-Complex.I*u.n) 0 := by
  apply f.invisible (b := -2*Complex.I*t)
  convert h.riccati using 1
  simp only [Curve.tilt,map_neg,map_mul,map_ofNat]
  have hn := u.nk
  field_simp
  ring

variable {a b d : ℂ}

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
    exact ih.D (Expansion.mem_iter u.state.2.2.2.2.1 n) hp

def response (N D t a b : ℂ) : ℕ → ℂ
  | 0 => b
  | j+1 => (N+D)*response N D t a b j + a*(N^j*t)

theorem Has.y_iter (hp : f.Has u.P (Complex.I*u.n) a) (hy : f.Has (u.Y/u.k) t b)
    (m : ℕ) : f.Has ((derivative ℂ)^[m] u.Y/u.k) ((Complex.I*u.n)^m*t)
      (response (Complex.I*u.n) f.speed t a b m) := by
  induction m with
  | zero =>
    rw [pow_zero,one_mul]
    exact hy
  | succ n ih =>
    rw [Function.iterate_succ_apply',response,pow_succ',mul_assoc]
    exact ih.next (Expansion.mem_iter u.state.2.2.2.2.2 n) hp

theorem Has.unique {x : Ser} (h : f.Has x a b) (g : f.Has x a d) : b = d := by
  apply sub_eq_zero.mp
  suffices hh : f.Has 0 0 (b-d) from hh.coeffs.2
  obtain ⟨l,i,hl⟩ := h
  obtain ⟨m,j,hm⟩ := g
  refine ⟨l-m,i-j,?_⟩
  convert hl.sub hm using 1
  simp only [map_sub,map_zero]
  ring

theorem Has.z_constraint (hp : f.Has u.P (Complex.I*u.n) a)
    (hz : f.Has (u.z/u.k) b d) : f.speed*d+a*b = 0 := by
  have he := hz.next u.E_z hp
  rw [u.Dz,mul_div_assoc] at he
  have hh := he.unique ((f.const (Complex.I*u.n)).mul hz)
  linear_combination hh

theorem speed_ne (f : Fraction w) (hk : w.o u.k = w.o u.z) : f.speed ≠ 0 :=
  mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn)
    (Rat.cast_ne_zero.mpr (f.bounds hk).1.ne')

theorem Has.z_zero (hp : f.Has u.P (Complex.I*u.n) a)
    (hz : f.Has (u.z/u.k) b d) (hk : w.o u.k = w.o u.z) (ha : a = 0) : d = 0 := by
  have hh := hp.z_constraint hz
  rw [ha,zero_mul,add_zero] at hh
  exact (mul_eq_zero.mp hh).resolve_left (f.speed_ne hk)

end Fraction

end

end QS.ClockCurve.Curve

end

/-! The opposite phase is O(1/k²) in the normalized modes. -/

public section

namespace QS.ClockCurve.Curve.Fraction

open TaylorField ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {f : Fraction w} {z : ℂ} {l m : ℕ}

theorem Has.exp {x : Ser} {a b : ℂ} (h : f.Has x a b) (m : ℕ) :
    ∃ d, f.Has (x^m) (a^m) d := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [pow_zero,map_one] using f.const 1
  | succ m ih =>
    obtain ⟨d,hd⟩ := ih
    rw [pow_succ,pow_succ]
    exact ⟨_,hd.mul h⟩

theorem lower_mode (f : Fraction w) (hk : w.o u.k = w.o u.z)
    (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    f.Has ((u.cosMode l m-c Complex.I*u.sinMode l m)/u.k^m) 0 0 := by
  apply f.invisible (b := 0)
  rw [map_zero,sub_zero,zero_div,sub_zero,u.minus hl hm]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
  have hh : u.k/u.z ∈ w.reg := Or.inr (by rw [w.law.div u.nk u.nz,hk,sub_self])
  convert w.reg.mul_mem (w.const (2*conj (u.amp l (j+1))))
    (w.reg.mul_mem hh (w.reg.mul_mem (w.reg.pow_mem (w.inv_mem w.pole.le) j)
      (w.reg.pow_mem (w.inv_mem f.pole.le) j))) using 1
  rw [pow_succ,pow_succ]
  simp only [inv_pow]
  have hn := u.nk
  have hz := u.nz
  field_simp

theorem Has.modes {a : ℂ} (h : f.Has (u.z/u.k) z a)
    (hk : w.o u.k = w.o u.z) (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    ∃ d, f.Has (u.cosMode l m/u.k^m) (u.amp l m*z^m) d ∧
      f.Has (u.sinMode l m/u.k^m) (-Complex.I*(u.amp l m*z^m)) (-Complex.I*d) := by
  obtain ⟨b,hb⟩ := h.exp m
  have he := (f.const (2*u.amp l m)).mul hb
  rw [div_pow,← mul_div_assoc,← u.plus hl hm] at he
  have hd := f.lower_mode hk hl hm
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

end QS.ClockCurve.Curve.Fraction
