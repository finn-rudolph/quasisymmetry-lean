module

public import QS.Lib.IndependentClockExclusionHighForms
public import QS.Data.RowLiftJetM
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At high spin check the strict inequalities at both ends s=m/2 and s=m. With integer degrees,
strictness gives a uniform saving min(1,m/2) on the entire segment. -/

@[expose] public section

namespace QS.ClockExclusion.Weight

open Cert RowLift ActiveClock PressurePlace.Face

noncomputable section

def gap (k d y : ℤ) (e : ℕ) :=
  let c := k-deg curvature e + 2*(y-deg spin e)
  let i := d-deg rate e
  let j := y-deg spin e
  decide (0 ≤ c ∧ 0 ≤ i+2*j ∧ 0 ≤ i+j ∧ (0 < c ∨ (0 < i+2*j ∧ 0 < i+j)))

def fastCheck (k d y : ℤ) (p : CPoly) (f : Form) : Bool :=
  f.ok && (addP p (negP f.code)).all (fun e => gap k d y e.2)

open Form in
def highM : Form :=
  let i := v 1
  let n := v 2
  let x := v 4
  let p := v 5
  let Y := v 12
  let r := v 13
  let s := v 14
  prod [num 12,sq i,sq Y,sum [
    prod [num (-186),sq i,n,cube Y],prod [num (-21),sq x,sq Y],
    prod [num (-82),x,p,sq Y],prod [num (-88),x,Y,r],
    prod [num 32,sq p,sq Y],prod [num (-296),p,Y,r],prod [num (-8),v 6,sq Y],
    prod [num 124,Y,s],times (num 188) (sq r)]]

theorem fastQ : fastCheck 0 2 2 jet_Q2_0 highQ = true := by decide +kernel
theorem fastM : fastCheck (-2) 2 4 jet_M_0 highM = true := by decide +kernel

def mPoly {K : Type*} [Field K] (i n x p t Y r s : K) :=
  12*i^2*Y^2*(-186*i^2*n*Y^3 -21*x^2*Y^2 -82*x*p*Y^2 -88*x*Y*r +
    32*p^2*Y^2 - 296*p*Y*r - 8*t*Y^2 + 124*Y*s + 188*r^2)

theorem highM_val {K : Type*} [Field K] (z : ℕ → K) :
    highM.val z = mPoly (z 1) (z 2) (z 4) (z 5) (z 6) (z 12) (z 13) (z 14) := by
  simp only [highM,Form.val,Form.sum,Form.prod,Form.sq,Form.cube,mPoly]
  push_cast
  ring

private theorem gap_le {c i j : ℤ} {s m : ℚ}
    (_hp : 0 < s) (hl : s ≤ m) (hu : m ≤ 2*s)
    (hg : 0 ≤ c ∧ 0 ≤ i+2*j ∧ 0 ≤ i+j ∧ (0 < c ∨ (0 < i+2*j ∧ 0 < i+j))) :
    min 1 (m/2) ≤ c+s*i+m*j := by
  obtain ⟨hc,h₁,h₂,hh⟩ := hg
  have e₁ : (0:ℚ) ≤ i + 2*(j:ℚ) := by exact_mod_cast h₁
  have e₂ : (0:ℚ) ≤ i + (j:ℚ) := by exact_mod_cast h₂
  rcases hh with h|⟨h,h'⟩
  · have he : (1:ℚ) ≤ c := by exact_mod_cast (show 1 ≤ c by omega)
    apply min_le_of_left_le
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) e₁,mul_nonneg (sub_nonneg.mpr hu) e₂]
  have he : (0:ℚ) ≤ c := by exact_mod_cast hc
  have ha : (1:ℚ) ≤ i + 2*(j:ℚ) := by exact_mod_cast (show 1 ≤ i+2*j by omega)
  have hb : (1:ℚ) ≤ i + (j:ℚ) := by exact_mod_cast (show 1 ≤ i+j by omega)
  apply min_le_of_right_le
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr ha),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]

theorem fast_le {s m : ℚ} {k d y : ℤ} {e : ℕ}
    (hp : 0 < s) (hl : s ≤ m) (hu : m ≤ 2*s) (hg : gap k d y e = true) :
    total s (2+m) e ≤ k + d*s + y*(2+m) - min 1 (m/2) := by
  simp only [gap,decide_eq_true_eq] at hg
  have h := gap_le hp hl hu hg
  push_cast at h
  unfold total
  linarith

end
end QS.ClockExclusion.Weight
