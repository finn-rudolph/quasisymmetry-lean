module

public import QS.Lib.ClockCurveExclusionJetIter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! At full speed the decaying phase is invisible to the first
two coefficients. In particular the first correction to the sine
is still −i times the first correction to the cosine. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField ActiveClock
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {r t L z : ℂ} {l m : ℕ}

theorem Jet.exp {x : Ser} {a b : ℂ} (h : Jet w x a b) (hk : w.o u.k < 0) (m : ℕ) :
    ∃ d, Jet w (x^m) (a^m) d := by
  induction m with
  | zero =>
    refine ⟨0,?_⟩
    simpa only [pow_zero,map_one] using Jet.const w 1
  | succ m ih =>
    obtain ⟨d,hd⟩ := ih
    rw [pow_succ,pow_succ]
    exact ⟨_,hd.mul hk h⟩

namespace Expansion

variable (h : Expansion w r L t)
include h

theorem z_jet (ht : t ≠ 0) (hr : r ≠ 0) :
    Jet w (u.z/u.k) (-u.n/(t*r)) (-L/r) := by
  rw [Jet,sub_mul,div_mul_cancel₀ _ u.nk]
  have hn := mul_ne_zero ht hr
  apply Higher.cancel w.law ((map_ne_zero c).mpr hn) (w.trivial _ hn)
  have he := h.curvature
  unfold Place.small at he
  convert he using 1
  simp only [map_div₀,map_mul,map_neg]
  have h₁ := (map_ne_zero c).mpr ht
  have h₂ := (map_ne_zero c).mpr hr
  field_simp
  ring

theorem lower_mode (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    Jet w ((u.cosMode l m-c Complex.I*u.sinMode l m)/u.k^m) 0 0 := by
  rw [Jet,map_zero,sub_zero,sub_zero,u.minus hl hm]
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
  have hs := (w.small_inv w.pole).mul (w.reg.mul_mem
    (w.const (2*conj (u.amp l (m+1))))
    (w.reg.mul_mem (w.reg.pow_mem (w.inv_mem w.pole.le) m)
      (w.reg.pow_mem (w.inv_mem h.hk.le) m)))
  convert hs using 1
  rw [pow_succ,pow_succ]
  simp only [inv_pow]
  have hk := u.nk
  field_simp

theorem modes (ht : t ≠ 0) (hr : r ≠ 0) (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    ∃ d, Jet w (u.cosMode l m/u.k^m) (u.amp l m*(-u.n/(t*r))^m) d ∧
      Jet w (u.sinMode l m/u.k^m) (-Complex.I*(u.amp l m*(-u.n/(t*r))^m)) (-Complex.I*d) := by
  obtain ⟨b,hb⟩ := (h.z_jet ht hr).exp h.hk m
  have he := (Jet.const w (2*u.amp l m)).mul h.hk hb
  rw [div_pow,← mul_div_assoc,← u.plus hl hm] at he
  have hd := h.lower_mode hl hm
  have hc := (Jet.const w (1/2)).mul h.hk (he.add hd)
  have hs := (Jet.const w (-Complex.I/2)).mul h.hk
    (he.add ((Jet.const w (-1)).mul h.hk hd))
  have h₂ := two_ne
  refine ⟨u.amp l m*b,?_,?_⟩
  · convert hc using 1
    · rw [map_div₀,map_one,map_ofNat]
      field_simp
      ring
    all_goals ring
  · convert hs using 1
    · rw [map_div₀,map_neg,map_ofNat,map_neg,map_one]
      have hk := pow_ne_zero m u.nk
      field_simp
      linear_combination 2*u.sinMode l m*ci_sq
    all_goals ring

end Expansion

end QS.ClockCurve.Curve
