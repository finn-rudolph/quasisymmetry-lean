module

public import QS.Lib.ClockCurveBranchModes
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! Interpretation of all 39 slots in the order-two and fractional tests. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField ActiveClock PressureRowModel Slice Slice.Lift

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B}

def Fits (z : Point) {w : EndPlace z.u} {B : Base w} (l : Layer B) (i : ℕ) :=
  l.J (jetVars z.u.d z.u.s i * B.h ^ weight i) ((forms i).a.val z.env)
    ((forms i).b.val z.env) ((forms i).d.val z.env) ((forms i).f.val z.env)

theorem power (z : Point) (f : Form) (j : ℕ) :
    (raised f j).val z.env = (f.val z.env)^j := by
  induction j with
  | zero => simp [raised,Form.val]
  | succ j ih => rw [raised,Form.val,ih,pow_succ']

namespace Has

variable (h : Has z l)
include h

theorem init {i : ℕ} (hi : i ≤ 4) : Fits z l i := by
  interval_cases i
  · rw [Fits,show weight 0 = 1 from rfl,zpow_one]
    change l.J (z.u.k * B.h) _ _ _ _
    norm_num [forms,k0,neg,Form.val,t,L,Point.env,U,div_eq_mul_inv]
    convert h.curv using 1 <;> ring
  · rw [Fits,show weight 1 = -1 from rfl,jet_k_inv z.u.hr z.u.hs]
    norm_num [forms,ki0,ti,neg,Form.prod,Form.sum,Form.sq,Form.val,Slice.Lift.n,L,
      Point.env,U,δ,χ]
    convert h.inv using 1 <;> simp [k,neg_mul]
    ring_nf
    simp
  · rw [Fits,show weight 2 = 0 from rfl,zpow_zero,mul_one,jet_n]
    change l.J (c z.u.n) z.u.n ((0:ℤ):ℂ) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    rw [Int.cast_zero]; exact Layer.J.const _ _
  · have he : jetVars z.u.d z.u.s 3 = c (z.u.n⁻¹) := by
      change Pressure.taylorAt (fun _ => z.u.d.profiles.n⁻¹) _ = _
      rw [taylor_const,Complex.ofReal_inv]
      rfl
    rw [Fits,show weight 3 = 0 from rfl,zpow_zero,mul_one,he]
    change l.J (c z.u.n⁻¹) z.u.n⁻¹ ((0:ℤ):ℂ) ((0:ℤ):ℂ) ((0:ℤ):ℂ)
    rw [Int.cast_zero]; exact Layer.J.const _ _
  · rw [Fits,show weight 4 = 0 from rfl,zpow_zero,mul_one]
    change l.J z.u.x _ _ _ _
    norm_num [forms,lam,neg,speed,Slice.Lift.n,Slice.Lift.J,X,Form.val,Point.env]
    convert h.tilt using 1 <;> unfold rate <;> ring

theorem p_slot {i : ℕ} (hi : 5 ≤ i) (hj : i < 12) : Fits z l i := by
  have he : weight i = 0 := by unfold weight; split_ifs <;> omega
  have hf : forms i = ⟨.num 0,.times (raised lam (i-5+1)) (Form.plus (.num 2) (neg L)),
    raised (Form.prod [lam,.num 3,half]) (i-5+1),
    Form.prod [raised lam (i-5+1),raised s (i-5),pLast]⟩ := by interval_cases i <;> rfl
  have hp := jet_p z.u.d z.u.s (i-5) (by omega)
  rw [show 5+(i-5) = i by omega,← Tilt.taylor_iter] at hp
  rw [Fits,he,hf,hp,zpow_zero,mul_one]
  simp only [Form.prod,Form.sum,Form.sq,Form.val,power,lam,neg,speed,Slice.Lift.n,
    Slice.Lift.J,X,U,s,δ,χ,pLast,half,L]
  norm_num [Point.env]
  convert h.p_iter (i-5) using 1 <;> simp only [rate,lastP,Curve.p,neg_mul] <;> ring

theorem y_slot {i : ℕ} (hi : 12 ≤ i) (hj : i < 19) : Fits z l i := by
  have he : weight i = 1 := by unfold weight; split_ifs <;> omega
  have hf : forms i = ⟨.times (raised speed (i-12)) Y0,
    if i = 12 then .times YOne Y0 else .num 0,
    Form.prod [raised (.times lam half) (i-12),.num 4,Y0],
    Form.prod [raised (.times lam (Form.plus s (.num (-1)))) (i-12),Y0,V]⟩ := by
      interval_cases i <;> rfl
  have hp := jet_Y z.u.d z.u.s (i-12) (by omega)
  rw [show 12+(i-12) = i by omega,← Tilt.taylor_iter] at hp
  rw [Fits,he,hf,hp,zpow_one]
  have h' := h.y_iter (i-12)
  simp only [show i - 12 = 0 ↔ i = 12 by omega] at h'
  simp only [apply_ite (fun x : Form => x.val z.env),Form.prod,Form.val,power,lam,neg,speed,
    Slice.Lift.n,Slice.Lift.J,YOne,Y0,G,s,V,half,L]
  norm_num [Point.env]
  convert h' using 1 <;> (try simp only [rate,Curve.Y,neg_mul]) <;> (try split_ifs) <;> ring

omit h in
theorem param {i : ℕ} (hi : 25 ≤ i) (hj : i < 39) : Fits z l i := by
  have h₁ : weight i = 0 := by unfold weight; split_ifs <;> omega
  have h₂ : forms i = ⟨.v i,.num 0,.num 0,.num 0⟩ := by interval_cases i <;> rfl
  have hh : jetVars z.u.d z.u.s i = c (z.env i) := by
    interval_cases i <;> exact taylor_const _ _
  rw [Fits,h₁,h₂,zpow_zero,mul_one,hh]
  simp only [Form.val,Int.cast_zero]
  exact Layer.J.const _ _

theorem mode {i : ℕ} (hi : 19 ≤ i) (hj : i < 25) : Fits z l i := by
  have ha := h.small_mode (j := 1) (by decide) (by unfold TransportPairs.slot; decide)
  have hb := h.high_mode (j := 2) (by decide) (by unfold TransportPairs.slot; decide) le_rfl
  have hc := h.small_mode (j := 3) (by decide) (by unfold TransportPairs.slot; decide)
  have hd := h.high_mode (j := 3) (by decide) (by unfold TransportPairs.slot; decide) (by decide)
  interval_cases i <;> rw [Fits] <;>
    norm_num [forms,weight,Form.val,Form.prod,neg,Slice.Lift.J,δ,Point.env]
  · exact ha.1
  · rw [← neg_mul,← mul_assoc]
    exact ha.2
  · exact hb.1
  · rw [← neg_mul]; exact hb.2
  · exact hc.1
  · exact hd.1

omit h in
theorem slots : (List.range 39).all (fun i =>
    (forms i).a.ok && (forms i).b.ok && (forms i).d.ok && (forms i).f.ok) = true := by
  decide +kernel

theorem input : Input l z.env data (jetVars z.u.d z.u.s) := by
  refine ⟨h.hd,h.hc,?_⟩
  intro i hi
  have he := List.all_eq_true.mp slots i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at he
  rw [data,packed_eval _ he.1.1.1,packed_eval _ he.1.1.2,packed_eval _ he.1.2,packed_eval _ he.2]
  change Fits z l i
  by_cases hj : i ≤ 4
  · exact h.init hj
  by_cases hk : i < 12
  · exact h.p_slot (by omega) hk
  by_cases hm : i < 19
  · exact h.y_slot (by omega) hm
  by_cases hn : i < 25
  · exact h.mode (by omega) hn
  exact param (by omega) hi

theorem rows : z.Rows := fun _ _ ht he => h.input.vanishes ht he

end Has
end QS.ClockCurve.Curve.Branch
