module

public import QS.Lib.ClockEndBalanceCalmCode
public import QS.Lib.ClockEndBalanceFullLinear
public import QS.Lib.ClockEndBalanceStationaryEnd
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact interpretation of the substitutions for the half-power test. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Slice.Lift Envelope Cap TaylorField
open Full (r0 r1 r26 r29 ra rb' rx wave)

noncomputable section

variable (u : Curve)

variable (w : EndPlace u)

def deviation := u.p-c (EndPlace.rate u (w.index u.k-1))

def X (i : ℕ) : Ser :=
  if i < 43 then Full.X u i else if i = 43 then c (w.index u.k:ℂ) else deviation u w

theorem raw {i : ℕ} (hi : i < 39) (he : low.wt i = 0) : X u w i = jetVars u.d u.s i := by
  rw [X,ite_eq_left (by omega),Full.X,ite_eq_left hi,scaled,he,Slice.scale,neg_zero,zpow_zero,mul_one]

theorem first {i : ℕ} (hi : i < 39) (he : low.wt i = 2) :
    X u w i = jetVars u.d u.s i / u.K := by
  rw [X,ite_eq_left (by omega),Full.X,ite_eq_left hi,scaled,he,show (2:ℤ) = ((2:ℕ):ℤ) from rfl,scaled_nat]
  rfl

theorem n_val : X u w 2 = c u.n := by rw [raw u w (by decide) rfl]; exact jet_n _ _
theorem j_val : X u w 39 = c Complex.I := rfl

theorem form (f : Form) : Packed.Gives (X u w) (asPacked f) (f.val (X u w)) := Form.eval_code _ _

theorem rules_ok (hp : u.Signature (1/2-w.index u.k : ℚ) ((w.index u.k)^2-4*w.index u.k/3+1/2 : ℚ)) (r : Packed.Rule) (hr : r ∈ rules) :
    r.Holds (X u w) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he : r = r0 ∨ r = r1 ∨ r = r26 ∨ r = r29 ∨ r = rB ∨ r = rC ∨ r = Full.ra ∨
      r = rb' ∨ r = rx ∨ r = rP ∨ r = rn ∨ r = rj := by
    simpa [rules,elementary,or_assoc] using hr
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u w 0*1))
    have h : X u w 0 = 1 := by
      change Slice.scale u ((1:ℕ):ℤ) u.k = 1
      rw [scaled_nat,pow_one,div_self u.nk]
    rw [h,one_mul,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u w 1*1))
    have h : X u w 1 = 1 := by
      change Slice.scale u (-1) (jetVars u.d u.s 1) = 1
      rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs,Slice.scale,neg_neg,zpow_one,
        inv_mul_cancel₀ u.nk]
    rw [h,one_mul,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.raw []) (((1:ℤ):Ser)*(X u w 26*1))
    rw [raw u w (by decide) rfl,show jetVars u.d u.s 26 = c u.B from taylor_const _ _,hp.1,
      map_zero,zero_mul,mul_zero]
    exact fun _ => Cert.eval_nil _
  · change Packed.Gives _ (Packed.raw []) (((1:ℤ):Ser)*(X u w 29*1))
    rw [raw u w (by decide) rfl,show jetVars u.d u.s 29 = c u.C₂₁ from taylor_const _ _,hp.2.1,
      map_zero,zero_mul,mul_zero]
    exact fun _ => Cert.eval_nil _
  · have hd : X u w 27-X u w 25 = c u.Δ := by
      rw [raw u w (i := 27) (by decide) rfl,raw u w (i := 25) (by decide) rfl,Δ,map_sub,
        show jetVars u.d u.s 27 = c (u.d.profiles.b 0 2 : ℂ) from taylor_const _ _,
        show jetVars u.d u.s 25 = c (u.d.profiles.b 2 0 : ℂ) from taylor_const _ _]
    rw [hp.2.2.1] at hd
    push_cast at hd
    simp only [map_add,map_sub,map_pow,map_div₀,map_one,map_ofNat,map_mul] at hd
    intro ok
    erw [form u w _ ok]
    change ((2:ℤ):Ser)*X u w 27 + (((2:ℤ):Ser)*c (w.index u.k:ℂ)+((-1:ℤ):Ser)) =
      ((2:ℤ):Ser)*(X u w 25*1)
    push_cast
    linear_combination 2*hd
  · have hd : X u w 28-X u w 30 = c u.C₀ := by
      rw [raw u w (i := 28) (by decide) rfl,raw u w (i := 30) (by decide) rfl,C₀,map_sub,
        show jetVars u.d u.s 28 = c (u.d.profiles.b 3 0 : ℂ) from taylor_const _ _,
        show jetVars u.d u.s 30 = c (u.d.profiles.b 1 2 : ℂ) from taylor_const _ _]
    rw [hp.2.2.2] at hd
    push_cast at hd
    simp only [map_add,map_sub,map_pow,map_div₀,map_one,map_ofNat,map_mul] at hd
    intro ok
    erw [form u w _ ok]
    change ((6:ℤ):Ser)*X u w 30 + (((6:ℤ):Ser)*(c (w.index u.k:ℂ)*c (w.index u.k:ℂ))+
      (((-8:ℤ):Ser)*c (w.index u.k:ℂ)+((3:ℤ):Ser))) = ((6:ℤ):Ser)*(X u w 28*1)
    push_cast
    linear_combination -6*hd
  · intro ok
    erw [form u w _ ok]
    change Full.wave u 1+((-1:ℤ):Ser)*(c Complex.I*X u w 19) = ((1:ℤ):Ser)*(X u w 20*1)
    rw [first u w (i := 19) (by decide) rfl,first u w (i := 20) (by decide) rfl,Full.wave]
    change _ + ((-1:ℤ):Ser)*(c Complex.I*(u.cosMode 1 1/u.K)) = ((1:ℤ):Ser)*(u.sinMode 1 1/u.K*1)
    push_cast
    ring
  · intro ok
    erw [form u w _ ok]
    change Full.wave u 2+((-1:ℤ):Ser)*(c Complex.I*X u w 21) = ((1:ℤ):Ser)*(X u w 22*1)
    rw [first u w (i := 21) (by decide) rfl,first u w (i := 22) (by decide) rfl,Full.wave]
    change _ + ((-1:ℤ):Ser)*(c Complex.I*(u.cosMode 2 2/u.K)) = ((1:ℤ):Ser)*(u.sinMode 2 2/u.K*1)
    push_cast
    ring
  · intro ok
    erw [form u w _ ok]
    change u.x+c (Complex.I*u.n)+((-1:ℤ):Ser)*(c Complex.I*X u w 2) = ((1:ℤ):Ser)*(X u w 4*1)
    rw [raw u w (i := 4) (by decide) rfl,n_val,map_mul]
    change _ = ((1:ℤ):Ser)*(u.x*1)
    push_cast
    ring
  · intro ok
    erw [form u w _ ok]
    change deviation u w+c Complex.I*X u w 2*(c (w.index u.k:ℂ)+((-1:ℤ):Ser)) =
      ((1:ℤ):Ser)*(X u w 5*1)
    rw [raw u w (i := 5) (by decide) rfl,n_val]
    change deviation u w+_ = ((1:ℤ):Ser)*(u.p*1)
    unfold deviation EndPlace.rate
    push_cast
    simp only [map_mul,map_sub,map_one]
    ring
  · change Packed.Gives _ (Packed.const 1) (((1:ℤ):Ser)*(X u w 2*(X u w 3*1)))
    rw [n_val,raw u w (by decide) rfl,show jetVars u.d u.s 3 = (c u.n)⁻¹ from jet_n_inv _ _,
      mul_one,mul_inv_cancel₀ u.cn,mul_one]
    exact Packed.num _ _
  · change Packed.Gives _ (Packed.const (-1)) (((1:ℤ):Ser)*(c Complex.I*(c Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,ci_sq]
    simpa only [Int.cast_neg,Int.cast_one] using Packed.num (X u w) (-1)

end

end QS.ClockCurve.Curve.Calm
