module

public import QS.Lib.ClockEndBalanceFullCode
public import QS.Lib.ClockEndBalanceStationaryEnd
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact interpretation of the substitutions for the half-power test. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Full

open ActiveClock Slice.Lift Envelope Cap TaylorField

noncomputable section

variable (u : Curve)

def wave (j : ℕ) := (u.sinMode j j + c Complex.I * u.cosMode j j) / u.K

def X (i : ℕ) : Ser :=
  if i < 39 then scaled u low.wt (jetVars u.d u.s) i else
  if i = 39 then c Complex.I else
  if i = 40 then u.x+c (Complex.I*u.n) else
  if i = 41 then wave u 1 else wave u 2

theorem raw {i : ℕ} (hi : i < 39) (he : low.wt i = 0) : X u i = jetVars u.d u.s i := by
  rw [X,ite_eq_left hi,scaled,he,Slice.scale,neg_zero,zpow_zero,mul_one]

theorem first {i : ℕ} (hi : i < 39) (he : low.wt i = 2) :
    X u i = jetVars u.d u.s i / u.K := by
  rw [X,ite_eq_left hi,scaled,he,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,scaled_nat]
  rfl

theorem third {i : ℕ} (hi : i < 39) (he : low.wt i = 4) :
    X u i = jetVars u.d u.s i / u.k^4 := by
  rw [X,ite_eq_left hi,scaled,he,show (4:ℤ) = ((4:ℕ):ℤ) from rfl,scaled_nat]

theorem n_val : X u 2 = c u.n := by rw [raw u (by decide) rfl]; exact jet_n _ _
theorem j_val : X u 39 = c Complex.I := rfl

theorem form (f : Form) : Packed.Gives (X u) (asPacked f) (f.val (X u)) := Form.eval_code _ _

theorem rules_ok (hp : u.Signature (-1/2) (1/6)) (r : Packed.Rule) (hr : r ∈ rules) :
    r.Holds (X u) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he : r = r0 ∨ r = r1 ∨ r = r26 ∨ r = r29 ∨ r = r25 ∨ r = r28 ∨ r = ra ∨
      r = rb' ∨ r = rx ∨ r = rn ∨ r = rj := by
    simpa [rules,elementary,or_assoc] using hr
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u 0*1))
    have h : X u 0 = 1 := by
      change Slice.scale u ((1:ℕ):ℤ) u.k = 1
      rw [scaled_nat,pow_one,div_self u.nk]
    rw [h,one_mul,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u 1*1))
    have h : X u 1 = 1 := by
      change Slice.scale u (-1) (jetVars u.d u.s 1) = 1
      rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,Slice.scale,neg_neg,zpow_one,
        inv_mul_cancel₀ u.nk]
    rw [h,one_mul,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.raw []) (((1:ℤ):Ser)*(X u 26*1))
    rw [raw u (by decide) rfl,show jetVars u.d u.s 26 = c u.B from taylor_const _ _,hp.1,
      map_zero,zero_mul,mul_zero]
    exact fun _ => Cert.eval_nil _
  · change Packed.Gives _ (Packed.raw []) (((1:ℤ):Ser)*(X u 29*1))
    rw [raw u (by decide) rfl,show jetVars u.d u.s 29 = c u.C₂₁ from taylor_const _ _,hp.2.1,
      map_zero,zero_mul,mul_zero]
    exact fun _ => Cert.eval_nil _
  · have hd : X u 27-X u 25 = c u.Δ := by
      rw [raw u (i := 27) (by decide) rfl,raw u (i := 25) (by decide) rfl,Δ,map_sub,
        show jetVars u.d u.s 27 = c (u.d.profiles.b 0 2 : ℂ) from taylor_const _ _,
        show jetVars u.d u.s 25 = c (u.d.profiles.b 2 0 : ℂ) from taylor_const _ _]
    rw [hp.2.2.1,map_div₀,map_neg,map_one,map_ofNat] at hd
    intro ok
    erw [form u _ ok]
    change ((2:ℤ):Ser)*X u 27+((1:ℤ):Ser) = ((2:ℤ):Ser)*(X u 25*1)
    push_cast
    linear_combination 2*hd
  · have hd : X u 28-X u 30 = c u.C₀ := by
      rw [raw u (i := 28) (by decide) rfl,raw u (i := 30) (by decide) rfl,C₀,map_sub,
        show jetVars u.d u.s 28 = c (u.d.profiles.b 3 0 : ℂ) from taylor_const _ _,
        show jetVars u.d u.s 30 = c (u.d.profiles.b 1 2 : ℂ) from taylor_const _ _]
    rw [hp.2.2.2,map_div₀,map_one,map_ofNat] at hd
    intro ok
    erw [form u _ ok]
    change ((6:ℤ):Ser)*X u 30+((1:ℤ):Ser) = ((6:ℤ):Ser)*(X u 28*1)
    push_cast
    linear_combination -6*hd
  · intro ok
    erw [form u _ ok]
    change wave u 1+((-1:ℤ):Ser)*(c Complex.I*X u 19) = ((1:ℤ):Ser)*(X u 20*1)
    rw [first u (i := 19) (by decide) rfl,first u (i := 20) (by decide) rfl,wave]
    change _ + ((-1:ℤ):Ser)*(c Complex.I*(u.cosMode 1 1/u.K)) = ((1:ℤ):Ser)*(u.sinMode 1 1/u.K*1)
    push_cast
    ring
  · intro ok
    erw [form u _ ok]
    change wave u 2+((-1:ℤ):Ser)*(c Complex.I*X u 21) = ((1:ℤ):Ser)*(X u 22*1)
    rw [first u (i := 21) (by decide) rfl,first u (i := 22) (by decide) rfl,wave]
    change _ + ((-1:ℤ):Ser)*(c Complex.I*(u.cosMode 2 2/u.K)) = ((1:ℤ):Ser)*(u.sinMode 2 2/u.K*1)
    push_cast
    ring
  · intro ok
    erw [form u _ ok]
    change u.x+c (Complex.I*u.n)+((-1:ℤ):Ser)*(c Complex.I*X u 2) = ((1:ℤ):Ser)*(X u 4*1)
    rw [raw u (i := 4) (by decide) rfl,n_val,map_mul]
    change _ = ((1:ℤ):Ser)*(u.x*1)
    push_cast
    ring
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u 2*(X u 3*1)))
    rw [n_val,raw u (by decide) rfl,show jetVars u.d u.s 3 = (c u.n)⁻¹ from jet_n_inv _ _,
      mul_one,mul_inv_cancel₀ u.cn,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.const (-1)) (((1:ℤ):Ser)*(c Complex.I*(c Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,ci_sq]
    simpa only [Int.cast_neg,Int.cast_one] using Packed.num (X u) (-1)

end

end QS.ClockCurve.Curve.Full
