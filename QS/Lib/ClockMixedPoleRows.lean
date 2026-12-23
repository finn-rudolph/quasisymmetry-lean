module

public import QS.Lib.ClockMixedPoleVariation
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-! Apply the checked indicial rows at arbitrary nonintegral order.
The slot proofs adapt ClockCurveExclusionFractionRows to the larger
window. The Q and C identities and all polynomial rules are unchanged. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Slice.Lift.Frac.Args

open ActiveClock TaylorField LaurentSeries RowLift
open Mixed (Gap)

noncomputable section

variable (v : Args)

def GapFits {w : EndPlace v.z.u} (f : Gap w) (i : ℕ) :=
  f.Has (scale v.z.u (weight i) (jetVars v.z.u.d v.z.u.s i))
    ((parts i).1.val v.env) ((changeAt i).val v.env)

variable {v} {w : EndPlace v.z.u} {f : Gap w}

theorem gapRate (hs : v.z.L = f.order) : delta.val v.env = f.speed := by
  change ((-1:ℤ):ℂ)*(Complex.I*(v.z.u.n*v.z.L)) = _
  rw [hs,Gap.speed]
  push_cast
  ring

theorem gapResponse (hs : v.z.L = f.order) (m : ℕ) :
    (response m).val v.env =
      Fraction.response (Complex.I*v.z.u.n) f.speed v.z.t v.p v.y m := by
  induction m with
  | zero => rfl
  | succ j ih =>
    rw [response,Form.val,Form.val,Form.val,ih,v.N,gapRate hs,Form.val,Form.val,v.power,v.N,
      Fraction.response]
    rfl

theorem gapP (hs : v.z.L = f.order) (hx : f.Has v.z.u.x (-Complex.I*v.z.u.n) 0)
    (hp : f.Has v.z.u.P (Complex.I*v.z.u.n) v.p) {i : ℕ}
    (hi : 5 ≤ i) (hj : i < 12) : v.GapFits f i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : (parts i).1 = .num 0 := by unfold parts; split_ifs <;> first | rfl | omega
  have h₃ : changeAt i = .times (raised delta (i-5)) a := by
    interval_cases i <;> rfl
  have he := jet_p v.z.u.d v.z.u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega] at he
  rw [GapFits,h₁,h₂,h₃,v.z.scale0,he,← Tilt.taylor_iter,Form.val,Int.cast_zero,
    Form.val,v.power,gapRate hs]
  exact hp.p_iter hx (i-5)

theorem gapY (hs : v.z.L = f.order) (hp : f.Has v.z.u.P (Complex.I*v.z.u.n) v.p)
    (hy : f.Has (v.z.u.Y/v.z.u.k) v.z.t v.y) {i : ℕ}
    (hi : 12 ≤ i) (hj : i < 19) : v.GapFits f i := by
  have h₁ : weight i = 1 := by unfold weight; split_ifs <;> omega
  have h₂ : (parts i).1.val v.env = (Complex.I*v.z.u.n)^(i-12)*v.z.t := by
    by_cases he : i = 12
    · subst i
      rw [Nat.sub_self,pow_zero,one_mul]
      rfl
    have hl : (parts i).1 = Form.times (raised speed (i-12)) t := by
      unfold parts
      split_ifs <;> first | rfl | omega
    rw [hl,Form.val,v.power,v.N]
    rfl
  have h₃ : changeAt i = response (i-12) := by interval_cases i <;> rfl
  have he := jet_Y v.z.u.d v.z.u.s (i-12) (by omega)
  rw [show 12+(i-12) = i by omega] at he
  rw [GapFits,h₁,h₂,h₃,v.z.scale1,he,← Tilt.taylor_iter,gapResponse hs]
  exact hp.y_iter hy (i-12)

theorem gapParam {i : ℕ} (hi : 25 ≤ i) (hj : i < 39) : v.GapFits f i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : parts i = (.v i,.num 0) := by interval_cases i <;> rfl
  have h₃ : changeAt i = (parts i).2 := by interval_cases i <;> rfl
  have hh : jetVars v.z.u.d v.z.u.s i = c (v.env i) := by
    interval_cases i <;> exact taylor_const _ _
  rw [GapFits,h₁,h₃,h₂,v.z.scale0,hh]
  simp only [Form.val,Int.cast_zero]
  exact f.const _

theorem gapStart (hx : f.Has v.z.u.x (-Complex.I*v.z.u.n) 0) {i : ℕ} (hi : i ≤ 4) : v.GapFits f i := by
  interval_cases i
  · have he : jetVars v.z.u.d v.z.u.s 0 = v.z.u.k := rfl
    rw [GapFits,he,show weight 0 = 1 from rfl,v.z.scale1,div_self v.z.u.nk]
    change f.Has 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using f.const 1
  · rw [GapFits,show jetVars v.z.u.d v.z.u.s 1 = v.z.u.k⁻¹ from jet_k_inv v.z.u.hr v.z.u.hs,show weight 1 = -1 from rfl,scale,neg_neg,
      zpow_one,inv_mul_cancel₀ v.z.u.nk]
    change f.Has 1 ((1:ℤ):ℂ) ((0:ℤ):ℂ)
    simpa only [map_one,Int.cast_one,Int.cast_zero] using f.const 1
  · rw [GapFits,jet_n,show weight 2 = 0 from rfl,v.z.scale0]
    change f.Has (c v.z.u.n) v.z.u.n ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact f.const _
  · have he : jetVars v.z.u.d v.z.u.s 3 = c (v.z.u.n⁻¹) := by
      change Pressure.taylorAt (fun _ => v.z.u.d.profiles.n⁻¹) _ = _
      rw [taylor_const,Complex.ofReal_inv]
      rfl
    rw [GapFits,he,show weight 3 = 0 from rfl,v.z.scale0]
    change f.Has (c (v.z.u.n⁻¹)) (v.z.u.n⁻¹) ((0:ℤ):ℂ)
    rw [Int.cast_zero]
    exact f.const _
  · rw [GapFits,show weight 4 = 0 from rfl,v.z.scale0]
    change f.Has v.z.u.x (((-1:ℤ):ℂ)*(Complex.I*v.z.u.n)) ((0:ℤ):ℂ)
    simpa only [Int.cast_zero,Int.cast_neg,Int.cast_one,neg_one_mul,neg_mul,one_mul] using hx

theorem gapInput (hk : w.o v.z.u.k < 0) (hu : f.Has v.z.u.k⁻¹ 0 0) (hs : v.z.L = f.order)
    (hx : f.Has v.z.u.x (-Complex.I*v.z.u.n) 0)
    (hp : f.Has v.z.u.P (Complex.I*v.z.u.n) v.p) (hy : f.Has (v.z.u.Y/v.z.u.k) v.z.t v.y)
    (ha : f.Has (v.z.u.cosMode 1 1/v.z.u.k^1) (v.z.lead 1 1) v.z.a)
    (ha' : f.Has (v.z.u.sinMode 1 1/v.z.u.k^1) (-Complex.I*v.z.lead 1 1) (-Complex.I*v.z.a))
    (hb : f.Has (v.z.u.cosMode 2 2/v.z.u.k^2) (v.z.lead 2 2) v.z.b)
    (hb' : f.Has (v.z.u.sinMode 2 2/v.z.u.k^2) (-Complex.I*v.z.lead 2 2) (-Complex.I*v.z.b))
    (hc : f.Has (v.z.u.cosMode 3 1/v.z.u.k^1) (v.z.lead 3 1) v.z.c')
    (hd : f.Has (v.z.u.cosMode 3 3/v.z.u.k^3) (v.z.lead 3 3) v.z.d) :
    Input (Gap.window hu) v.env source (jetVars v.z.u.d v.z.u.s) := by
  refine ⟨hk,?_⟩
  intro i hi
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp slots i (List.mem_range.mpr hi))
  change f.Has _ (Packed.val v.env (packed (parts i).1)) (Packed.val v.env (packed (changeAt i)))
  rw [packed_eval _ h₁,packed_eval _ h₂]
  change v.GapFits f i
  by_cases hl : i ≤ 4
  · exact gapStart hx hl
  by_cases hp' : i < 12
  · exact gapP hs hx hp (by omega) hp'
  by_cases hn : i < 19
  · exact gapY hs hp hy (by omega) hn
  by_cases hm : 25 ≤ i
  · exact gapParam hm hi
  have h' : 19 ≤ i := by omega
  have h'' : i ≤ 24 := by omega
  interval_cases i
  · rw [GapFits,show weight 19 = (1:ℕ) from rfl,v.z.scaleN]
    exact ha
  · rw [GapFits,show weight 20 = (1:ℕ) from rfl,v.z.scaleN]
    change f.Has (v.z.u.sinMode 1 1/v.z.u.k^1) (((-1:ℤ):ℂ)*Complex.I*v.z.lead 1 1)
      (((-1:ℤ):ℂ)*Complex.I*v.z.a)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using ha'
  · rw [GapFits,show weight 21 = (2:ℕ) from rfl,v.z.scaleN]
    exact hb
  · rw [GapFits,show weight 22 = (2:ℕ) from rfl,v.z.scaleN]
    change f.Has (v.z.u.sinMode 2 2/v.z.u.k^2) (((-1:ℤ):ℂ)*Complex.I*v.z.lead 2 2)
      (((-1:ℤ):ℂ)*Complex.I*v.z.b)
    simpa only [Int.cast_neg,Int.cast_one,neg_one_mul] using hb'
  · rw [GapFits,show weight 23 = (1:ℕ) from rfl,v.z.scaleN]
    exact hc
  · rw [GapFits,show weight 24 = (3:ℕ) from rfl,v.z.scaleN]
    exact hd


variable (v : Args) (ht : v.z.t^2 = v.z.u.g)

open Packed in
include ht in
theorem gapChecked {w : EndPlace v.z.u} {f : Gap w} {hu : f.Has v.z.u.k⁻¹ 0 0}
    (hi : Input (Gap.window hu) v.env source (jetVars v.z.u.d v.z.u.s))
    {d : ℤ} {l : Cert.CPoly} {goal : Form} (hh : Frac.check d l goal = true)
    (he : Cert.eval (jetVars v.z.u.d v.z.u.s) l = 0) : goal.val v.env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hh
  have h₁ : Gives v.env (reduce false source d l).lo 0 := fun _ => (hi.both (d := d) hv he).2
  have h₂ := embed v.env goal
  have h₃ := ((num v.env 24).mul h₁).rewriteAll
    (rs := [rb] ++ elementary) (by
      intro j h
      rcases List.mem_cons.mp h with rfl | h
      · exact v.rule_b ht
      exact v.elem j h)
  have h₄ := ((num v.env 24).mul h₂).rewriteAll (rs := [] ++ elementary) v.elem
  exact (mul_left_cancel₀ (by norm_num : ((24:ℤ):ℂ) ≠ 0) (h₃.checked h₄ hc)).symm

open ActiveClock Form

variable (v : Args) {w : EndPlace v.z.u} {f : Gap w}

theorem gapRows {hu : f.Has v.z.u.k⁻¹ 0 0} (ht : v.z.t^2 = v.z.u.g) (hs : v.z.L = f.order)
    (hi : Input (Gap.window hu) v.env source (jetVars v.z.u.d v.z.u.s)) :
    Response v.z.u.n v.z.t v.p v.y f.order := by
  have hu : U.val v.env = 4*v.z.t^2+1 := by
    simp only [U,g,Form.sq,val]
    push_cast
    change 4*(v.z.t*v.z.t)+1 = _
    ring
  have hv : V.val v.env = v.z.t*(4*f.order-6) := by
    simp only [V,val]
    push_cast
    change v.z.t*(4*v.z.L + -6) = _
    rw [hs]
    ring
  have hR : R.val v.env = v.z.t*(16*(f.order:ℂ)*v.z.t^2+7*f.order-74*v.z.t^2-23) := by
    simp only [R,sum,prod,g,Form.sq,val]
    push_cast
    change v.z.t*(16*(v.z.L*(v.z.t*v.z.t))+(7*v.z.L+(-74*(v.z.t*v.z.t) + -23))) = _
    rw [hs]
    ring
  have hS : S.val v.env = 16*(f.order:ℂ)^2*v.z.t^2-(f.order:ℂ)^2-
      98*f.order*v.z.t^2+f.order+108*v.z.t^2 := by
    simp only [S,sum,prod,g,Form.sq,neg,val]
    push_cast
    change 16*(v.z.L*v.z.L*(v.z.t*v.z.t))+(-1*(v.z.L*v.z.L)+
      (-98*(v.z.L*(v.z.t*v.z.t))+(v.z.L+108*(v.z.t*v.z.t)))) = _
    rw [hs]
    ring
  have q₀ := v.gapChecked ht hi q v.z.u.four_rows.1.q
  have c₀ := v.gapChecked ht hi c₃ v.z.u.four_rows.1.c
  have hl : L.val v.env = (f.order:ℂ) := hs
  have hn : n.val v.env = v.z.u.n := rfl
  have hj : J.val v.env = Complex.I := rfl
  have ha : a.val v.env = v.p := rfl
  have hb : b.val v.env = v.y := rfl
  simp only [Q,C,prod,lin,val,hu,hv,hR,hS,hl,hn,hj,ha,hb] at q₀ c₀
  push_cast at q₀ c₀
  have hh : (f.order:ℂ) - 3 ≠ 0 := by
    have hm : f.order - 3 ≠ 0 := sub_ne_zero.mpr (by simpa using f.off 3)
    exact_mod_cast hm
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0) v.z.u.nn) hh)
    linear_combination q₀
  · apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-6:ℂ) ≠ 0) v.z.u.nn)
    linear_combination c₀

end

end QS.ClockCurve.Curve.Slice.Lift.Frac.Args

end
