module

public import QS.Proofs.PlaceTiltLiftBase
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The irrational cubic for simultaneous linear tilt and spin. Modulo 31 its homogenization
has no zero except the origin. This excludes every positive rational
resonance, including those between orders three and five. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Both

private theorem finite_test : ∀ a b : ZMod 31,
    143492*a^3-2805516*a^2*b+16999595*a*b^2-32205205*b^3 = 0 →
    a = 0 ∧ b = 0 := by decide +kernel

theorem cubic (r : ℚ) :
    143492*(r:ℂ)^3-2805516*(r:ℂ)^2+16999595*(r:ℂ)-32205205 ≠ 0 := by
  intro he
  have hr : 143492*r^3-2805516*r^2+16999595*r-32205205 = 0 := by exact_mod_cast he
  have hd : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hi : 143492*(r.num:ℤ)^3-2805516*r.num^2*r.den+16999595*r.num*r.den^2-
      32205205*(r.den:ℤ)^3 = 0 := by
    have hh : 143492*(r.num:ℚ)^3-2805516*(r.num:ℚ)^2*r.den+16999595*(r.num:ℚ)*r.den^2-
        32205205*(r.den:ℚ)^3 = 0 := by
      have hx : (r.num:ℚ) = r*r.den := (div_eq_iff hd).mp (Rat.num_div_den r)
      rw [hx]
      linear_combination (r.den:ℚ)^3 * hr
    exact_mod_cast hh
  have hz := congrArg (fun x : ℤ => (x : ZMod 31)) hi
  push_cast at hz
  obtain ⟨ha,hb⟩ := finite_test _ _ hz
  have ha' := (ZMod.intCast_zmod_eq_zero_iff_dvd r.num 31).mp ha
  have hb' := (ZMod.intCast_zmod_eq_zero_iff_dvd (r.den:ℤ) 31).mp (by simpa using hb)
  have han : 31 ∣ r.num.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr ha'
  have hbn : 31 ∣ r.den := by exact_mod_cast hb'
  exact (by decide : ¬ Nat.Coprime 31 31) (r.reduced.of_dvd han hbn)

noncomputable section

def P (r : ℂ) := 4948*r^2+77144*r-24740
def Q (r : ℂ) := 2474*r-6185
def B (r : ℂ) := 7422*r^4-144729*r^3-1094226*r^2-1366083*r+1128144
def D (r : ℂ) := -14844*r^3+1129802*r^2+410175*r-9104420

theorem invert {r : ℚ} (h : 0 < r) {S X U : ℂ} (hs : 3711*S^2 = -119795)
    (hq : P r*X + Q r*S*U = 0) (hc : B r*S*X + D r*U = 0) : X = 0 ∧ U = 0 := by
  have he : P r*D r - Q r*B r*S^2 =
      3619*(r:ℂ)*(r+3)*(143492*(r:ℂ)^3-2805516*(r:ℂ)^2+16999595*(r:ℂ)-32205205) := by
    unfold P D Q B
    linear_combination -(2474*(r:ℂ)-6185) *
      (7422*(r:ℂ)^4-144729*(r:ℂ)^3-1094226*(r:ℂ)^2-1366083*(r:ℂ)+1128144) * hs / 3711
  have hn : P r*D r - Q r*B r*S^2 ≠ 0 := by
    rw [he]
    have hr : (r:ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have h3 : (r:ℂ)+3 ≠ 0 := by exact_mod_cast (show r+3 ≠ 0 by linarith)
    simp [hr,h3,cubic r]
  constructor
  · apply mul_left_cancel₀ hn
    linear_combination D r*hq - Q r*S*hc
  · apply mul_left_cancel₀ hn
    linear_combination P r*hc - B r*S*hq

end
end QS.PressurePlace.LiftJet.Line.Both
