module

public import QS.Proofs.AlgSignedLimitSystem
public import QS.Proofs.AlgSignedLimitTend
public import QS.Proofs.AlgSignedLimitTable
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Read the three equations at infinity with a common multiplier.
Differentiating a finite input gives zero residue. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K G a b w v ρ : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {A B W V F L D d c : ℂ} (p : Clock K E o)

def growth (o : R → ℚ) (G : R) := -o G

namespace Clock

include p

theorem hlim (hg : G ≠ 0) : Tend p (radial E G) (growth o G : ℂ) := by
  rw [growth,Rat.cast_neg]
  exact p.log hg

theorem jlim (hg : G ≠ 0) : Tend p (accel E G) ((growth o G : ℂ)^2) := by
  have hh := p.hlim hg
  have he : accel E G = E (radial E G) + radial E G^2 := by
    rw [radial,accel,div_eq_mul_inv (E G),E.leibniz,E.leibniz_inv]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [he]
  simpa only [zero_add] using hh.diff.add (hh.pow 2)

theorem ksmall : Tend p K⁻¹ 0 :=
  Tend.small.mpr (.inr (by rw [p.order.inv p.trans.ne_zero,p.pole];norm_num))

theorem zlim (c : ℂ) : Tend p (direction K c) 0 := by
  simpa only [direction,div_eq_mul_inv,inv_pow,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
    (Tend.const p c).mul (p.ksmall.pow 2)

theorem ord_normed (hg : G ≠ 0) : o (normed K G) = 2 - growth o G := by
  have hk := p.trans.ne_zero
  rw [normed,p.order.div hg (pow_ne_zero _ hk),pow_two,p.order.mul _ _ hk hk,p.pole,growth]
  ring

theorem gn (hg : G ≠ 0) : normed K G ≠ 0 := div_ne_zero hg (pow_ne_zero _ p.trans.ne_zero)

end Clock

namespace Tend

variable {p}
variable (ha : Tend p a A) (hb : Tend p b B)
  (hv : Tend p v V) (hw : Tend p w W)

include ha hb in
theorem vel_lim (hw : Tend p w W) : Tend p (vel E a b w) 0 := by
  change Tend p ((a-b)*E w) _
  simpa only [mul_zero] using (ha.sub hb).mul hw.diff

include ha hb hv hw

omit ha hb hv in
theorem first : Tend p (jets (vel E a b) v w 1) W := by rw [jets_one];exact hw

theorem second_lim : Tend p (jets (vel E a b) v w 2) (second V W) := by
  rw [jets,jets_one,Nat.cast_one,one_mul]
  simpa only [zero_add,second] using (vel_lim ha hb hw).add ((hw.add hv).mul hw)

theorem third_lim : Tend p (jets (vel E a b) v w 3) (third V W) := by
  have ht := second_lim ha hb hv hw
  rw [jets,Nat.cast_ofNat]
  simpa only [zero_add,third] using (vel_lim ha hb ht).add ((hw.add ((num p 2).mul hv)).mul ht)

end Tend

-- The two calculated forms have 30 and 71 terms before combining jets.
set_option maxHeartbeats 1600000 in
theorem compare_rows
    (e : Equations E a b v w (radial E G) (accel E G) (normed K G)
      (algebraMap ℂ R d) (direction K c))
    (hg : G ≠ 0) (ha : Tend p a A) (hb : Tend p b B) (hv : Tend p v V) (hw : Tend p w W)
    (hF : Tend p (ρ*normed K G) F) (hL : Tend p (ρ*a) L)
    (hD : Tend p (ρ*(algebraMap ℂ R d*b^2)) D) :
    Table A B V W (growth o G) d F L D := by
  have hh := p.hlim hg
  have hj := p.jlim hg
  have hd := Tend.const p d
  have hZ := p.zlim c
  have hs := ((ha.sub hb).mul hh).sub hw
  have h₁ := Tend.first (a := a) (b := b) (v := v) hw
  have h₂ := Tend.second_lim ha hb hv hw
  have h₃ := Tend.third_lim ha hb hv hw
  have h₄ := Tend.first (a := a) (b := b) (v := v) hs
  have h₅ := Tend.second_lim ha hb hv hs
  have h₆ := Tend.third_lim ha hb hv hs
  have hq := e.speed
  obtain ⟨hc,hm⟩ := e.rows
  constructor
  · refine Tend.transfer ?_ (Tend.zero p) (congrArg (ρ * ·) hq |>.trans (mul_zero _))
    rw [Q,mul_sub,mul_add,←mul_assoc,←mul_assoc ρ a]
    refine Tend.sub ?_ hD
    apply Tend.add
    · apply Tend.mul hF
      unfold pq
      repeat' first | assumption | apply Tend.add | apply Tend.sub | apply Tend.mul |
        apply Tend.pow | exact Tend.num p _
    · apply Tend.mul hL
      unfold sq
      repeat' first | assumption | apply Tend.sub | apply Tend.mul | exact Tend.num p _
  · refine Tend.transfer ?_ (Tend.zero p) (congrArg (ρ * ·) hc |>.trans (mul_zero _))
    rw [C,mul_add,←mul_assoc,←mul_assoc ρ a]
    apply Tend.add
    · apply Tend.mul hF
      unfold cp other pc
      repeat' first | assumption | apply Tend.add | apply Tend.sub | apply Tend.mul |
        apply Tend.neg | apply Tend.pow | exact Tend.num p _
    · apply Tend.mul hL
      unfold sc
      repeat' first | assumption | apply Tend.add | apply Tend.sub | apply Tend.mul |
        apply Tend.pow | exact Tend.num p _
  · refine Tend.transfer ?_ (Tend.zero p) (congrArg (ρ * ·) hm |>.trans (mul_zero _))
    rw [M,mul_add,←mul_assoc,←mul_assoc ρ a]
    apply Tend.add
    · apply Tend.mul hF
      unfold mp other pm
      repeat' first | assumption | apply Tend.add | apply Tend.sub | apply Tend.mul |
        apply Tend.neg | apply Tend.pow | exact Tend.num p _
    · apply Tend.mul hL
      unfold sm
      repeat' first | assumption | apply Tend.add | apply Tend.sub | apply Tend.mul |
        apply Tend.neg | apply Tend.pow | exact Tend.num p _


end

end QS.ParticularAlg.ConicEnd
