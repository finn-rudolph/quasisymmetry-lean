module

public import QS.Lib.ClockCurveExclusionWindow
public import QS.Lib.ClockCurveExclusionLiftData
public import QS.Lib.ClockCurveExclusionLift
public import QS.Lib.ClockCurveExclusionLeadingCode
public import QS.Lib.ClockCurveExclusionJetIter
public import QS.Lib.ClockCurveExclusionFirstTilt
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FieldSimp

/-! Taking the value at a logarithmic place. This specialization
of the coefficient arithmetic needs no first derivative estimate. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock TaylorField LaurentSeries IntermediateField

noncomputable section

variable {u : Curve} (w : EndPlace u)

def AtValue (x : Ser) (a : ℂ) := w.small (x-c a)

namespace AtValue

variable {w} {x y : Ser} {a b : ℂ}

theorem fixed (w : EndPlace u) (a : ℂ) : AtValue w (c a) a := Or.inl (sub_self _)

theorem regular (h : AtValue w x a) : x ∈ w.reg := by
  simpa only [sub_add_cancel] using w.reg.add_mem (Place.small.regular h) (w.const a)

theorem add (h : AtValue w x a) (g : AtValue w y b) : AtValue w (x+y) (a+b) := by
  unfold AtValue at *
  convert h.add g using 1
  rw [map_add]
  ring

theorem mul (h : AtValue w x a) (g : AtValue w y b) : AtValue w (x*y) (a*b) := by
  have hx := h.regular
  unfold AtValue at *
  convert (g.mul hx).add (h.mul (w.const b)) using 1
  rw [map_mul]
  ring

theorem pow (h : AtValue w x a) (j : ℕ) : AtValue w (x^j) (a^j) := by
  induction j with
  | zero => simpa only [pow_zero,map_one] using fixed w 1
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem D (h : AtValue w x a) (he : x ∈ u.E) : AtValue w (derivative ℂ x) 0 := by
  rw [AtValue,map_zero,sub_zero]
  exact w.D_small he h.regular

theorem next (h : AtValue w (x/u.k) a) (he : x ∈ u.E)
    (hk : w.o u.k = w.o u.z) :
    AtValue w (derivative ℂ x/u.k) (Complex.I*u.n*a) := by
  have hp : AtValue w u.P (Complex.I*u.n) := w.speed_one hk
  convert (h.D (div_mem he u.state.1)).add (hp.mul h) using 1
  · rw [div_eq_mul_inv,div_eq_mul_inv,derivative_mul,derivative_inv u.nk,P]
    have hn := u.nk
    field_simp
    ring
  · rw [zero_add]

end AtValue

def leading : Slice.Window u where
  base := w
  keep := false
  rel x a b := AtValue w x a ∧ b = 0
  const a := ⟨AtValue.fixed w a,rfl⟩
  add h g := ⟨h.1.add g.1,by rw [h.2,g.2,add_zero]⟩
  mul _ h g := ⟨h.1.mul g.1,by rw [h.2,g.2,mul_zero,zero_mul,add_zero]⟩
  step hk h := by
    refine ⟨?_,rfl⟩
    rw [AtValue,map_zero,sub_zero,mul_comm]
    exact (w.small_inv hk).mul h.1.regular
  coeffs h₀ h := by
    have he := h.1
    rw [AtValue,zero_sub,← map_neg] at he
    exact ⟨neg_eq_zero.mp (Place.small.const_zero he),h.2⟩

end

end QS.ClockCurve.Curve

end

/-! Leading oscillator and derivative slots in the full-speed case. -/

public section

namespace QS.ClockCurve.Curve.AtValue

open ActiveClock TaylorField LaurentSeries
open scoped ComplexConjugate

variable {u : Curve} {w : EndPlace u} {t z : ℂ} {l m : ℕ}

theorem p_iter (hk : w.o u.k = w.o u.z) (hx : AtValue w u.x (-Complex.I*u.n)) (i : ℕ) :
    AtValue w ((derivative ℂ)^[i] u.p) 0 := by
  induction i with
  | zero =>
    have hp : AtValue w u.P (Complex.I*u.n) := w.speed_one hk
    rw [Function.iterate_zero_apply,u.pn]
    convert hp.add hx using 1
    ring
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact ih.D (Expansion.mem_iter u.state.2.2.2.2.1 j)

theorem Y_iter (hk : w.o u.k = w.o u.z) (hy : AtValue w (u.Y/u.k) t) (i : ℕ) :
    AtValue w ((derivative ℂ)^[i] u.Y/u.k) ((Complex.I*u.n)^i*t) := by
  induction i with
  | zero => rw [pow_zero,one_mul]; exact hy
  | succ j ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact ih.next (Expansion.mem_iter u.state.2.2.2.2.2 j) hk

theorem modes (hz : AtValue w (u.z/u.k) z) (hk : w.o u.k < 0) (hl : l ≤ 4) (hm : TransportPairs.slot l m) :
    AtValue w (u.cosMode l m/u.k^m) (u.amp l m*z^m) ∧
      AtValue w (u.sinMode l m/u.k^m) (-Complex.I*(u.amp l m*z^m)) := by
  have hb := hz.pow m
  have he := (AtValue.fixed w (2*u.amp l m)).mul hb
  rw [div_pow,← mul_div_assoc,← u.plus hl hm] at he
  have hd : AtValue w ((u.cosMode l m-c Complex.I*u.sinMode l m)/u.k^m) 0 := by
    rw [AtValue,u.minus hl hm,map_zero,sub_zero,div_eq_mul_inv,← inv_pow]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm.1)
    rw [pow_succ,pow_succ]
    convert (w.small_inv hk).mul (w.reg.mul_mem (w.const (2*conj (u.amp l (j+1))))
      (w.reg.mul_mem (w.reg.pow_mem (w.inv_mem w.pole.le) (j+1))
        (w.reg.pow_mem (w.inv_mem hk.le) j))) using 1
    ring
  have hc := (AtValue.fixed w (1/2)).mul (he.add hd)
  have hs := (AtValue.fixed w (-Complex.I/2)).mul
    (he.add ((AtValue.fixed w (-1)).mul hd))
  have h₂ := two_ne
  refine ⟨?_,?_⟩
  · convert hc using 1
    · rw [map_div₀,map_one,map_ofNat]
      field_simp
      ring
    · ring
  · convert hs using 1
    · rw [map_div₀,map_neg,map_ofNat,map_neg,map_one]
      have hk' := pow_ne_zero m u.nk
      field_simp
      linear_combination 2*u.sinMode l m*ci_sq
    · ring

end QS.ClockCurve.Curve.AtValue

end

/-! Assemble the normalized leading values. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Coords

open ActiveClock TaylorField LaurentSeries

variable {z : Coords} {w : EndPlace z.u}

theorem top_input (hk : w.o z.u.k = w.o z.u.z) (hx : AtValue w z.u.x (-Complex.I*z.u.n))
    (hy : AtValue w (z.u.Y/z.u.k) z.t)
    (hz : AtValue w (z.u.z/z.u.k) (-z.u.n/(z.t*z.r))) :
    Input (leading w) z.env init (jetVars z.u.d z.u.s) := by
  have hl := hk.trans_lt w.pole
  refine ⟨hl,?_⟩
  intro i hi
  have hh := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots i (List.mem_range.mpr hi))).1
  change AtValue w _ (Packed.val z.env (packed (parts i).1)) ∧ Packed.val z.env Pair.zeroP = 0
  refine ⟨?_,Pair.val_zero _⟩
  rw [packed_eval _ hh]
  by_cases hp : i < 5
  · interval_cases i
    · rw [show jetVars z.u.d z.u.s 0 = z.u.k from rfl,show weight 0 = 1 from rfl,
        z.scale1,div_self z.u.nk]
      change AtValue w 1 ((1:ℤ):ℂ)
      simpa only [map_one,Int.cast_one] using AtValue.fixed w 1
    · rw [show jetVars z.u.d z.u.s 1 = z.u.k⁻¹ from jet_k_inv z.u.hr z.u.hs,show weight 1 = -1 from rfl,scale,neg_neg,
        zpow_one,inv_mul_cancel₀ z.u.nk]
      change AtValue w 1 ((1:ℤ):ℂ)
      simpa only [map_one,Int.cast_one] using AtValue.fixed w 1
    · rw [jet_n,show weight 2 = 0 from rfl,z.scale0]
      exact AtValue.fixed w z.u.n
    · have he : jetVars z.u.d z.u.s 3 = c (z.u.n⁻¹) := by
        change Pressure.taylorAt (fun _ => z.u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he,show weight 3 = 0 from rfl,z.scale0]
      exact AtValue.fixed w _
    · rw [show weight 4 = 0 from rfl,z.scale0]
      change AtValue w z.u.x (((-1:ℤ):ℂ)*(Complex.I*z.u.n))
      simpa only [Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,one_mul] using hx
  by_cases hp' : i < 12
  · have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
    have h₂ : (parts i).1 = .num 0 := by unfold parts; split_ifs <;> first | rfl | omega
    have he := jet_p z.u.d z.u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    rw [h₁,h₂,z.scale0,he,← Tilt.taylor_iter,Form.val,Int.cast_zero]
    exact AtValue.p_iter hk hx (i-5)
  by_cases hj : i < 19
  · have h₁ : weight i = 1 := by unfold weight; split_ifs <;> omega
    have h₂ : (parts i).1.val z.env = (Complex.I*z.u.n)^(i-12)*z.t := by
      by_cases he : i = 12
      · subst i
        rw [Nat.sub_self,pow_zero,one_mul]
        rfl
      have ht : (parts i).1 = Form.times (raised speed (i-12)) Lift.t := by
        unfold parts
        split_ifs <;> first | rfl | omega
      rw [ht,Form.val,z.power]
      rfl
    have he := jet_Y z.u.d z.u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    rw [h₁,h₂,z.scale1,he,← Tilt.taylor_iter]
    exact AtValue.Y_iter hk hy (i-12)
  by_cases hm : 25 ≤ i
  · exact Jet.first (param hm hi) hl
  have ha := hz.modes hl (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  have hb := hz.modes hl (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  have h₁ : 19 ≤ i := by omega
  have h₂ : i ≤ 24 := by omega
  interval_cases i
  · rw [show weight 19 = (1:ℕ) from rfl,z.scaleN]
    exact ha.1
  · rw [show weight 20 = (1:ℕ) from rfl,z.scaleN]
    change AtValue w (z.u.sinMode 1 1/z.u.k^1) (((-1:ℤ):ℂ)*Complex.I*z.lead 1 1)
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
    exact ha.2
  · rw [show weight 21 = (2:ℕ) from rfl,z.scaleN]
    exact hb.1
  · rw [show weight 22 = (2:ℕ) from rfl,z.scaleN]
    change AtValue w (z.u.sinMode 2 2/z.u.k^2) (((-1:ℤ):ℂ)*Complex.I*z.lead 2 2)
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
    exact hb.2
  · rw [show weight 23 = (1:ℕ) from rfl,z.scaleN]
    exact (hz.modes hl (by decide : 3 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)).1
  · rw [show weight 24 = (3:ℕ) from rfl,z.scaleN]
    exact (hz.modes hl (by decide : 3 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)).1

end QS.ClockCurve.Curve.Slice.Lift.Coords

end

/-! Recover both leading profiles from the signed full-speed limits,
before estimating any first correction to Y/k or P. -/

public section

namespace QS.ClockCurve.Curve

open ActiveClock Slice Slice.Lift

namespace Slice.Lift.Coords

variable (z : Coords) {w : EndPlace z.u}
variable (hi : Input (leading w) z.env init (jetVars z.u.d z.u.s))
include hi

open Packed in
theorem initial_val {l : Cert.CPoly} {rules : List Packed.Rule} {goal : Form}
    (hh : initial l rules goal = true)
    (hr : ∀ r ∈ rules, r.Holds z.env) (he : Cert.eval (jetVars z.u.d z.u.s) l = 0) :
    goal.val z.env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hh
  have h₁ : Gives z.env (reduce false init 2 l).hi 0 := fun _ => (hi.both (d := 2) hv he).1
  have h₂ := embed z.env goal
  have h₃ := ((num z.env 24).mul h₁).rewriteAll
    (rs := rules ++ elementary) (by
      intro r h
      exact (List.mem_append.mp h).elim (hr r) (z.elem r))
  have h₄ := ((num z.env 24).mul h₂).rewriteAll (rs := [] ++ elementary) z.elem
  exact (mul_left_cancel₀ (by norm_num : ((24:ℤ):ℂ) ≠ 0) (h₃.checked h₄ hc)).symm

open Form in
theorem initial_g : z.t^2 = z.u.g := by
  have hq := z.initial_val hi initial_Q (by simp) z.u.four_rows.1.q
  simp only [qInit,prod,sum,Form.sq,g,val] at hq
  push_cast at hq
  change 3*(z.u.n*z.u.n*(2*z.u.d.profiles.b 2 0 +
    (-2*(Complex.I*z.u.B)+(-2*z.u.d.profiles.b 0 2+(-1 + -6*(z.t*z.t)))))) = 0 at hq
  apply mul_left_cancel₀ (pow_ne_zero 2 z.u.nn)
  unfold Curve.g Curve.Δ
  linear_combination -hq/18

open Form in
theorem initial_c (ht : z.t^2 = z.u.g) :
    6*(z.u.C₀-Complex.I*z.u.C₂₁) = 58*z.u.g^2+8*z.u.g+1 := by
  have hm := z.initial_val hi initial_M (by
    intro q hq
    have h : q = rb := by simpa using hq
    rw [h]
    exact z.rule_b ht) z.u.four_rows.1.m
  have hg : g.val z.env = z.u.g := (pow_two _).symm.trans ht
  simp only [mInit,prod,sum,Form.sq,val,hg] at hm
  push_cast at hm
  change 24*(z.u.n*z.u.n*(6*z.u.d.profiles.b 3 0+
    (-6*(Complex.I*z.u.C₂₁)+(-6*z.u.d.profiles.b 1 2+
    (-1+(-8*z.u.g + -58*(z.u.g*z.u.g))))))) = 0 at hm
  apply mul_left_cancel₀ (pow_ne_zero 2 z.u.nn)
  unfold C₀
  linear_combination hm/24

end Slice.Lift.Coords

theorem EndPlace.leading_profile {u : Curve} (w : EndPlace u) {t : ℂ}
    (hk : w.o u.k = w.o u.z) (hx : w.small (u.x-c (-Complex.I*u.n)))
    (hy : AtValue w (u.Y/u.k) t) (ht : t ≠ 0) :
    t^2 = u.g ∧ 6*(u.C₀-Complex.I*u.C₂₁) = 58*u.g^2+8*u.g+1 := by
  have ho : w.o (u.z/u.k) = 0 := by rw [w.law.div u.nz u.nk,hk,sub_self]
  obtain ⟨a,ha⟩ := w.residue (u.mem_E.mp (div_mem u.E_z u.state.1))
    (Or.inr ho.ge) u.nz w.pole.ne
  have ha' : a ≠ 0 := by
    intro hz
    rw [hz,map_zero,sub_zero] at ha
    exact (ha.resolve_left (div_ne_zero u.nz u.nk)).ne ho.symm
  let z : Coords := ⟨u,t,0,-u.n/(t*a),0,0,0,0⟩
  have hc : -u.n/(t*(-u.n/(t*a))) = a := by
    have h₀ := u.nn
    field_simp
  have hz : AtValue w (u.z/u.k) (-u.n/(t*z.r)) := by
    change AtValue w (u.z/u.k) (-u.n/(t*(-u.n/(t*a))))
    rw [hc]
    exact ha
  have hi := Coords.top_input (z := z) (w := w) hk hx hy hz
  exact ⟨z.initial_g hi,z.initial_c hi (z.initial_g hi)⟩

end QS.ClockCurve.Curve
