module

public import QS.Lib.ClockEndBalanceReverse
public import QS.Lib.ClockEndBalanceStationaryElim
public import QS.Lib.ClockEndBalanceStationaryTest
public import QS.Lib.ClockEndBalanceSignature
public import QS.Lib.ClockCurveExclusionCases
import QS.Lib.ClockLeadingMatchApply
import QS.Lib.ClockLeadingMatchCheck
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Bounded spin after the stationary equations

Only three clock speeds remain. At the half-speed pole there are no
harmonics of degrees one and two or of index three. At three quarters
the leading third harmonic is determined.
-/

public section

namespace QS.ClockCurve.Curve

open ActiveClock Envelope Rates

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a b l m : ℂ}

theorem EndPlace.forbidden (v : EndPlace u) (hk : v.o u.k < 0) {j i d : ℕ}
    (hj : j ≤ 4) (hm : TransportPairs.slot j i)
    (ha : u.cosMode j i/u.k^d ∈ v.reg) (he : d*v.index u.k < i) :
    ¬u.present j i := by
  intro hp
  obtain ⟨hn,ho⟩ := (v.phase_exact hj hm hp).1
  have hh := (v.mem.mp ha).resolve_left (div_ne_zero hn (pow_ne_zero _ u.nk))
  rw [v.law.div hn (pow_ne_zero _ u.nk),ho,v.law.pow u.nk] at hh
  rw [EndPlace.index,← mul_div_assoc,div_lt_iff_of_neg v.pole] at he
  exact (not_le.mpr he) (sub_nonneg.mp hh)

theorem EndPlace.absent_at (v : EndPlace u) {j i d : ℕ}
    (hj : j ≤ 4) (hm : TransportPairs.slot j i) (ha : AtValue v (u.cosMode j i/u.k^d) 0)
    (he : d*v.index u.k = i) : ¬u.present j i := by
  intro hp
  obtain ⟨hn,ho⟩ := (v.phase_exact hj hm hp).1
  rw [AtValue,map_zero,sub_zero] at ha
  have hh := ha.resolve_left (div_ne_zero hn (pow_ne_zero _ u.nk))
  rw [v.law.div hn (pow_ne_zero _ u.nk),ho,v.law.pow u.nk] at hh
  rw [EndPlace.index,← mul_div_assoc,div_eq_iff v.pole.ne] at he
  rw [he,sub_self] at hh
  exact lt_irrefl _ hh

theorem Signed.growing (h : Signed w 1) : AtValue w u.x (-Complex.I*u.n) := by
  simpa only [EndPlace.rate,Rat.cast_neg,Rat.cast_one,mul_neg,mul_one,neg_mul] using h.hx

/-- On the three exceptional third matches the non-oscillatory remainders in C₄₂ and 3is C₄₃
coincide. Evaluate their difference. The input pairs are in +i units on both signs. This
single coefficient suffices for both the stationary and divergent tests. -/
theorem Rates.third_projection_raw (h : Signed w s)
    (hr : 4*w.index u.k = 1 ∨ (4*w.index u.k = 3 ∧ s = -1))
    (hy : u.Y ∈ w.reg ∨ (¬u.present 1 1 ∧ ∃ t, t ≠ 0 ∧ AtValue w (u.Y/u.k) t))
    (ha : AtValue w (u.cosMode 1 1/u.K) 0) (hb : ¬u.present 2 2)
    (hl : AtValue w (u.cosMode 3 1/u.k^4) (Complex.I*(u.n^3*l)))
    (hm : AtValue w (u.cosMode 3 3/u.k^4) (Complex.I*(u.n^3*m))) :
    (1-3*(s:ℂ))*l + 9*(s-1)*m = 0 :=
  LeadingMatch.third LeadingMatch.verified h hr hy ha hb hl hm

namespace Rates.Stationary

variable (f : Stationary w s t a b l m)
include f

/-- The one C₄₂ coefficient needed at negative half speed.
The N and M combination already gives 37a = 36. -/
theorem negative_half_raw (hs : s = -1) (hr : w.index u.k = 1/2) : 7*a-36 = 0 := by
  have hg := f.pair.hb.regular
  rw [mul_one] at hg
  exact LeadingMatch.half LeadingMatch.verified.1 f hs hr
    (w.forbidden f.fit.signed.hk (d := 2) (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hg (by norm_num [hr]))

/-- Stationary C₄₂ at third-harmonic matches. -/
theorem third_entries : ThirdTests (w.index u.k) s l m := by
  intro hr
  have hh : 2*w.index u.k ≠ 1 ∧ 2*w.index u.k < 2 := by
    rcases hr with hr|⟨hr,_⟩ <;> constructor <;> linarith
  have ha : a = 0 := by by_contra hn; exact hh.1 (f.pair.ma hn)
  have h₁ := f.pair.ha
  rw [ha,mul_zero,mul_zero] at h₁
  have h₂ := f.pair.hb.regular
  rw [mul_one] at h₂
  have hk : w.o u.k < 0 := f.fit.signed.hk
  have hb := w.forbidden hk (d := 2) (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) h₂ (by simpa using hh.2)
  have hy := (f.fit.spin 0).regular
  change u.Y/1 ∈ w.reg at hy
  rw [div_one] at hy
  have hl : AtValue w (u.cosMode 3 1/(u.k^4*1)) (Complex.I*(u.n^3*l)) := f.fit.hl
  have hm : AtValue w (u.cosMode 3 3/(u.k^4*1)) (Complex.I*(u.n^3*m)) := f.fit.hm
  rw [mul_one] at hl hm
  exact third_projection_raw f.fit.signed hr (Or.inl hy) h₁ hb hl hm

theorem negative_pilots (hN : testN = true) (hR : Reverse.test = true) (hs : s = -1) :
    a = 0 ∧ b = 0 := by
  have he := f.reverse_eq hs pilot_leading hN hR
  have ha : a = 0 := by
    by_contra hn
    have hr : w.index u.k = 1/2 := by linarith [f.pair.ma hn]
    have hl : l = 0 := by by_contra h; linarith [f.ml h]
    have hm : m = 0 := by by_contra h; linarith [f.mm h]
    rw [hr,hl,hm] at he
    push_cast at he
    have hu := f.negative_half_raw hs hr
    have hh : (12960:ℂ) = 0 := by linear_combination 7*he-444*hu
    norm_num at hh
  refine ⟨ha,?_⟩
  by_contra hb
  have ht := f.pair.mb hb
  rw [show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]] at ht
  have hr : w.index u.k = 1 := by linarith
  have hl : l = 0 := by by_contra h; linarith [f.ml h]
  have hm : m = 0 := by by_contra h; linarith [f.mm h]
  norm_num [hr,ha,hl,hm] at he

theorem speeds (hN : testN = true) (hR : Reverse.test = true) :
    s = 1 ∧ a = 0 ∧ (w.index u.k = 1/2 ∨ w.index u.k = 1 ∨ (w.index u.k = 3/4 ∧ m = 1/72)) := by
  have h : Signed w s := f.fit.signed
  exact eliminate (w.positive h.hk) h.sign f.pair.ma (fun hs => (f.negative_pilots hN hR hs).1) f.ml f.mm
    f.third_entries (f.second_eq (f.negative_pilots hN hR) pilot_leading hN)

theorem signature (hs : s = 1) (ha : a = 0) :
    u.Signature (1/2-w.index u.k : ℚ) ((w.index u.k)^2-4*w.index u.k/3+1/2 : ℚ) := by
  have hf := (finite w s t a b l m).u₀_read.mp (Point.q_bounded f.fit rfl)
  dsimp only [finite] at hf
  have hm := f.first_eq (fun hx => by rw [hs] at hx; norm_num at hx) pilot_leading
  rw [hs,ha,Rat.cast_one] at hf hm
  apply real_signature
  · push_cast
    linear_combination hf/6
  · push_cast
    linear_combination hm/144

theorem half_absent (hr : w.index u.k = 1/2) (ha : a = 0) : u.NoEarly := by
  have h : Signed w s := f.fit.signed
  have hh := f.pair.ha
  rw [ha,mul_zero,mul_zero] at hh
  have hg := f.pair.hb.regular
  rw [mul_one] at hg
  have hm : u.cosMode 3 3/(u.k^4*1) ∈ w.reg := f.fit.hm.regular
  rw [mul_one] at hm
  refine ⟨w.absent_at (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) (d := 2) hh (by norm_num [hr]),
    w.forbidden h.hk (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) (d := 2) hg (by norm_num [hr]),
    w.forbidden h.hk (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3) (d := 4) hm (by norm_num [hr])⟩

end Rates.Stationary

end QS.ClockCurve.Curve
