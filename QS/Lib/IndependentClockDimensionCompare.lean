module

public import QS.Lib.IndependentClockDimensionGrading
public import QS.Lib.IndependentClockDimensionTop
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The leading equations for the two possible degrees of W. We use
the acceleration equation twice in the quadratic case. This avoids a
quartic-row calculation and its rank test. -/

public section

namespace QS.IndependentClock.Conic

open ActiveClock ActiveClock.Polar ActiveClock.Packed MomentField IntermediateField

variable {K : Type*} [Field K] [Algebra ℝ K] {R : IntermediateField ℝ K}
  {D : Derivation ℤ K K} {P Q J : K → K} {X Y U V w b e : K} {x : ℕ → K}

def Law (R : IntermediateField ℝ K) (D : Derivation ℤ K K) (X Y U V : K) (m : ℕ) : Prop :=
  Deg R X (m*2) (D (D Y)-(U*X*D Y+V*X^2*Y))

theorem law {a c : K} {m : ℕ} (h : Orbit x D)
    (hc : c ∈ R) (ha : x 40 = a*x 4+c) (hm : 1 ≤ m)
    (hv : Ca x ∈ R) (hg : ∀ i ∈ ratesState, Deg R (x 4) (m*tiltGrade i) (x i)) :
    Law R D (x 4) (x 41) (Ch x-4*a) (Cw x+Ca x*a) m := by
  unfold Law
  rw [h.dw, acceleration h, ha]
  unfold principal
  rw [ha]
  have hW : Deg R (x 4) m (x 41) := by
    simpa [tiltGrade] using hg 41 (by decide)
  have hH : Deg R (x 4) (m*2) (x 42) := hg 42 (by decide)
  have hs := weighted tilt_check.2 tilt_sum hg
  have hl := hH.coeff_mul (R.mul_mem (R.neg_mem (ofNat_mem _ 4)) hc)
  have hr := (Deg.var.mul hW).coeff_mul (R.mul_mem hv hc)
  convert (hl.add (hr.mono (by omega))).add hs using 1
  ring

variable (s : Layers R X D P Q J)
include s

theorem fourth (hd : D X-X^2 ∈ R) (hu : U ∈ R) (hv : V ∈ R)
    (hw : w ∈ R) (hb : b ∈ R) (he : e ∈ R)
    (hy : Y = w*X^2 + b*X + e) (hl : Law R D X Y U V 2) : P (P w) = 0 := by
  have hX : Deg R X 2 (D X) := by
    simpa only [sub_add_cancel] using (Deg.const hd).add (Deg.X R X 2)
  have hy' : Deg R X 1 (Y-w*X^2) := by
    rw [hy, add_assoc, add_sub_cancel_left]
    exact (Deg.var.coeff_mul hb).add (.const he)
  have hW : Deg R X 2 Y := by
    simpa only [sub_add_cancel] using (hy'.mono (by decide : 1 ≤ 2)).add
      ((Deg.X R X _).coeff_mul hw)
  have hH := hW.derive s.bound (hX.mono (by decide))
  have hH' := s.leading_two (n := 1) hX hw hy'
  have hh := s.leading_two (n := 3) hX (s.top.mem _ hw) hH'
  have hdH : Deg R X 5 (D (D Y)) := by
    unfold Law at hl
    have ht := ((Deg.var.coeff_mul hu).mul hH).add
      ((((Deg.X R X 2).coeff_mul hv).mul hW).mono (by decide))
    simpa only [sub_add_cancel] using (hl.mono (by decide : 2*2 ≤ 5)).add ht
  exact Deg.top s.trans (s.top.mem _ (s.top.mem _ hw)) hdH hh (by decide)

theorem third (hd : D X-X^2 ∈ R) (hu : U ∈ R) (hv : V ∈ R)
    (hw : w ∈ R) (hp : P w = 0) (hp' : P (Q w) = 0) (hb : b ∈ R) (he : e ∈ R)
    (hy : Y = w*X^2 + b*X + e) (hl : Law R D X Y U V 2) : P (P b) = 0 := by
  have hX : Deg R X 2 (D X) := by
    simpa only [sub_add_cancel] using (Deg.const hd).add (Deg.X R X 2)
  have hW : Deg R X 2 Y := by
    rw [hy]
    exact (((Deg.X R X 2).coeff_mul hw).add
      ((Deg.var.coeff_mul hb).mono (by decide))).add (.const he)
  have hH' := s.cubic hd hw hp hb he hy
  have hc := R.add_mem (R.add_mem (s.mid.mem _ hw) (R.mul_mem (ofNat_mem _ 2) hw))
    (s.top.mem _ hb)
  have hH : Deg R X 3 (D Y) := by
    simpa only [sub_add_cancel] using (hH'.mono (by decide : 2 ≤ 3)).add
      ((Deg.X R X _).coeff_mul hc)
  have hh := s.leading_two (n := 2) hX hc hH'
  have hdH : Deg R X 4 (D (D Y)) := by
    unfold Law at hl
    have ht := ((Deg.var.coeff_mul hu).mul hH).add (((Deg.X R X 2).coeff_mul hv).mul hW)
    simpa only [sub_add_cancel] using hl.add ht
  have ht := Deg.top s.trans (s.top.mem _ hc) hdH hh (by decide)
  have h2 : P 2 = 0 := by simpa only [map_ofNat] using s.top.const 2
  rw [s.top.add _ (R.add_mem (s.mid.mem _ hw) (R.mul_mem (ofNat_mem _ 2) hw)) _
    (s.top.mem _ hb), s.top.add _ (s.mid.mem _ hw) _ (R.mul_mem (ofNat_mem _ 2) hw),
    s.top.mul _ (ofNat_mem _ 2) _ hw, hp', hp, h2] at ht
  simpa using ht

theorem second_law (hd : D X-X^2 ∈ R) (hu : U ∈ R) (hv : V ∈ R)
    (hp : ∀ z ∈ R, P z = 0) (hb : b ∈ R) (he : e ∈ R)
    (hy : Y = b*X + e) (hl : Law R D X Y U V 1) :
    Q (Q b) = (U-3)*Q b+(U+V-2)*b := by
  have hq := s.mid.mem _ hb
  have hy' : Deg R X 0 (Y-b*X^(0+1)) := by
    rw [hy, pow_one, add_sub_cancel_left]
    exact .coeff he
  have hH : Deg R X 1 (D Y-(Q b+b)*X^2) := by
    simpa using s.leading_one (n := 0) hd hp hb hy'
  have ht := s.leading_one (n := 1) hd hp (R.add_mem hq hb) hH
  have hf : Deg R X 2 (D (D Y) - (U*(Q b+b)+V*b)*X^3) := by
    have hh := ((Deg.var.coeff_mul hu).mul hH).add
      (((Deg.X R X 2).coeff_mul hv).mul_coeff he)
    unfold Law at hl
    rw [show D (D Y)-(U*(Q b+b)+V*b)*X^3 =
      (D (D Y)-(U*X*D Y+V*X^2*Y))+(U*X*(D Y-(Q b+b)*X^2)+V*X^2*e) by rw [hy]; ring]
    exact hl.add hh
  simp only [one_add_one_eq_two] at ht
  have h := Deg.compare s.trans (R.add_mem (s.mid.mem _ (R.add_mem hq hb))
    (R.mul_mem (ofNat_mem _ 2) (R.add_mem hq hb)))
    (R.add_mem (R.mul_mem hu (R.add_mem hq hb)) (R.mul_mem hv hb)) ht hf (by decide)
  rw [s.mid.add _ hq _ hb] at h
  linear_combination h

end QS.IndependentClock.Conic
