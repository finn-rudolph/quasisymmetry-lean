module

public import QS.Lib.ClockOrdinaryPoleIntegerData
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The rewrite rules for integer jets use only the speed and
tilt identities, the stated profile equations and n n⁻¹ = 1. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Integral

open Slice.Lift (asPacked embed)

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {a r : ℂ}

theorem right {z : ℕ → ℂ} {n : ℤ} {s : List ℕ} {p : Form}
    (he : p.val z = (n:ℂ) * (s.map z).prod) :
    Packed.Rule.Holds ⟨n,s,asPacked p⟩ z := by
  rw [Packed.Rule.Holds]
  exact fun ho => (embed z p ho).trans he

theorem common_ok (w : Approx h a r 0 3) : ni.Holds (env w) := by
  apply right
  change ((1:ℤ):ℂ) = ((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1))
  rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]

theorem rs_ok (w : Approx h a r 0 3) (hr : r^2 = -1/4) : rs.Holds (env w) := by
  apply right
  change ((-1:ℤ):ℂ) = ((4:ℤ):ℂ)*(r*(r*1))
  rw [mul_one,← pow_two,hr]
  norm_num

theorem pp_ok (w : Approx h a r 0 3) {p : Form} (hp : p.val (env w) = u.d₀) :
    (pp p).Holds (env w) := by
  apply right
  simp only [Form.sum,Form.val,hp]
  change ((2:ℤ):ℂ) + ((-4:ℤ) * (u.d.profiles.b 2 0:ℂ) +
    ((2:ℤ) * (u.d.profiles.b 0 2:ℂ) + (-1:ℤ)*u.d₀)) =
      ((1:ℤ):ℂ)*((u.d.profiles.pp:ℂ)*1)
  unfold d₀
  push_cast
  ring

theorem tilt_ok (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) : tilt.Holds (env w) := by
  apply right
  simp only [Form.prod,Form.sq,Form.val,A,N,R]
  change ((4:ℤ):ℂ)*(r*(w.x.coeff 1*w.x.coeff 1 + u.n*u.n)) =
    ((1:ℤ):ℂ)*(w.x.coeff 2*1)
  rw [w.fast_tilt hr]
  push_cast
  ring

theorem speed_ok (w : Approx h a r 0 3) {p : Form} (hp : p.val (env w) = w.p.coeff 1) :
    (speed p).Holds (env w) := by
  apply right
  change p.val (env w) = ((1:ℤ):ℂ)*(w.p.coeff 1 * 1)
  rw [hp,mul_one,Int.cast_one,one_mul]

theorem vanish_ok (w : Approx h a r 0 3) {i : ℕ} (hi : env w i = 0) :
    (vanish i).Holds (env w) := by
  apply right
  change ((0:ℤ):ℂ) = ((1:ℤ):ℂ)*(env w i * 1)
  rw [hi,zero_mul,mul_zero,Int.cast_zero]

theorem fast_ok (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) :
    ∀ z ∈ fastRules, Packed.Rule.Holds z (env w) := by
  intro z hz
  have he : z = ni ∨ z = rs := by simpa [fastRules,common,List.mem_replicate] using hz
  rcases he with rfl|rfl
  · exact common_ok w
  exact rs_ok w hr

theorem second_ok (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) (hp : w.p.coeff 1 = 0) :
    ∀ z ∈ secondRules, Packed.Rule.Holds z (env w) := by
  intro z hz
  have he : z = speed (.num 0) ∨ z = tilt ∨ z ∈ fastRules := by simpa [secondRules] using hz
  rcases he with rfl|rfl|hh
  · exact speed_ok w (by rw [hp,Form.val,Int.cast_zero])
  · exact tilt_ok w hr
  exact fast_ok w hr z hh

theorem fastD_val (w : Approx h a r 0 3) : fastD.val (env w) = 12*u.Δ+7 := by
  simp only [fastD,Form.val,delta_val]
  norm_num

theorem third_ok (w : Approx h 0 r 0 3) (hr : r^2 = -1/4) (hp : w.p.coeff 1 = 0)
    (hx : (w.x.coeff 1)^2 = -u.n^2/2) (hb : u.B = 0) (hc : u.C₂₁ = 0)
    (hd : u.d₀ = 12*u.Δ+7) :
    ∀ z ∈ thirdRules, Packed.Rule.Holds z (env w) := by
  intro z hz
  have he : z = speed (.num 0) ∨ z = vanish 26 ∨ z = vanish 29 ∨ z = pp fastD ∨
      z = tilt ∨ z = tiltSq ∨ z ∈ fastRules := by
    simpa [thirdRules,List.mem_replicate,or_assoc] using hz
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|hh
  · exact speed_ok w (by rw [hp,Form.val,Int.cast_zero])
  · exact vanish_ok w hb
  · exact vanish_ok w hc
  · exact pp_ok w ((fastD_val w).trans hd.symm)
  · exact tilt_ok w hr
  · apply right
    change ((-1:ℤ):ℂ)*(u.n*u.n) = ((2:ℤ):ℂ)*(w.x.coeff 1*(w.x.coeff 1*1))
    rw [mul_one,← pow_two,← pow_two,hx]
    push_cast
    ring
  exact fast_ok w hr z hh

theorem linear_ok (w : Approx h r r 0 3) (hr : r ≠ 0) (hd : u.d₀ = 8+80*r^2) :
    ∀ z ∈ linearRules, Packed.Rule.Holds z (env w) := by
  intro z hz
  have he : z = speed (.times (.num 2) A) ∨ z = pp linearD ∨ z = ni := by
    simpa [linearRules,common,List.mem_replicate] using hz
  rcases he with rfl|rfl|rfl
  · apply speed_ok
    change ((2:ℤ):ℂ) * w.x.coeff 1 = _
    rw [w.linear_speed hr]
    norm_num
  · apply pp_ok
    change ((8:ℤ):ℂ) + ((80:ℤ):ℂ)*(r*r) = _
    rw [hd,pow_two]
    norm_num
  exact common_ok w

end Series.Integral

end

end QS.ClockCurve.Curve.OrdinaryPole
