module

public import QS.Lib.ClockOrdinaryPoleCubic
public import QS.Lib.ClockOrdinaryPoleDivergentCode
public import QS.Lib.ClockOrdinaryPoleVariation
public import QS.Lib.ClockOrdinaryPoleRules
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two fractional equations at divergent spin. Their determinant is a nonzero multiple of the cubic tested over the rationals. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

variable {u : Curve} {v : Place} {r s a y t : ℂ}

def qa (t : ℂ) := 4948*t^2+77144*t-24740
def qy (t : ℂ) := 2474*t-6185
def ca (t : ℂ) := 143254496*t^4-2793462672*t^3-21120020768*t^2-26367223344*t+21774683392
def cy (t : ℂ) := 18362028*t^3-1397565074*t^2-507386475*t+11262167540

theorem nonsingular {j : ℚ} (ht : 0 < j) (hs : s^2 = 119795/57904) :
    qa j * cy j - s^2*qy j*ca j ≠ 0 := by
  have hh : 143492*(j:ℂ)^3-2805516*(j:ℂ)^2+16999595*(j:ℂ)-32205205 ≠ 0 :=
    by exact_mod_cast cubic j
  have hj : (j:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hn : (j:ℂ)+3 ≠ 0 := by exact_mod_cast (by positivity : 0 < j+3).ne'
  rw [hs,show qa j * cy j - 119795/57904*qy j*ca j =
    -4476703*(j:ℂ)*((j:ℂ)+3)*(143492*(j:ℂ)^3-2805516*(j:ℂ)^2+
      16999595*(j:ℂ)-32205205) by unfold qa qy ca cy; ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hj) hn) hh

theorem solve {j : ℚ} (ht : 0 < j) (hr : r ≠ 0) (hs : s^2 = 119795/57904)
    (hq : -3*((j:ℂ)+2)*(qa j*(r*a)+qy j*(s*y)) = 0)
    (hc : 9*(ca j*(s*(r*a))+cy j*y) = 0) : a = 0 ∧ y = 0 := by
  have hj : (j:ℂ)+2 ≠ 0 := by exact_mod_cast (by positivity : 0 < j+2).ne'
  have he := (mul_eq_zero.mp hq).resolve_left (mul_ne_zero (by norm_num) hj)
  have he' := (mul_eq_zero.mp hc).resolve_left (by norm_num)
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (nonsingular ht hs) hr)
    linear_combination cy j*he - qy j*s*he'
  apply mul_left_cancel₀ (nonsingular ht hs)
  linear_combination qa j*he' - ca j*s*he

theorem pp_ok {z : ℕ → ℂ} (hd : Code.d.val z = 177/4) : pp₀.Holds z := by
  apply Integral.right
  simp only [Code.d,Form.sum,Form.val,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil] at hd ⊢
  push_cast at hd ⊢
  linear_combination 4*hd

theorem r_ok {z : ℕ → ℂ} (hr : (z 39)^2 = -3711/57904) : r₂.Holds z := by
  apply Integral.right
  change ((-3711:ℤ):ℂ) = ((57904:ℤ):ℂ)*(z 39*(z 39*1))
  rw [mul_one,← pow_two,hr]
  norm_num

theorem u_ok {z : ℕ → ℂ} {i : ℕ} (hs : (z i)^2 = 119795/57904) : (u₂ i).Holds z := by
  apply Integral.right
  change ((119795:ℤ):ℂ) = ((57904:ℤ):ℂ)*(z i*(z i*1))
  rw [mul_one,← pow_two,hs]
  norm_num

def env (u : Curve) (r s t a y : ℂ) (z : ℕ → ℂ) (i : ℕ) :=
  if i = 44 then s else Indicial.env u r t a 0 y z i

theorem data (f : Gap u v) (z : ℕ → ℂ)
    (hx : f.Has (u.x/u.k) r a) (hp : f.Has (u.P/u.k) r ((1+(f.order:ℂ))*a))
    (hy : f.Has (u.Y/u.k) s y)
    (hh : ∀ i, 19 ≤ i → i < 25 → f.Has (jetVars u.d u.s i) (z i) 0) :
    fractional.Data (.gap f) (env u r s f.order a y z) := by
  refine ⟨rfl,hx,?_,hy,rfl,rfl,?_⟩
  · change f.Has _ r ((((1:ℤ):ℂ)+(f.order:ℂ))*a)
    rw [Int.cast_one]
    exact hp
  intro i hi hj
  change f.Has _ (env u r s f.order a y z i) ((0:ℤ):ℂ)
  rw [Int.cast_zero,env,ite_eq_right (by omega : i ≠ 44),Indicial.env,
    ite_eq_right (by omega : i ≠ 2),ite_eq_right (by omega : i ≠ 3)]
  by_cases hm : i < 25
  · rw [ite_eq_left hm]
    exact hh i hi hm
  rw [ite_eq_right hm,ite_eq_left hj]
  have hc : jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [hc]
  exact f.const _

theorem no_variation (hr : r^2 = -3711/57904) (hs : s^2 = 119795/57904)
    (hd : u.d₀ = 177/4) (hg : fracTests = true) : NoVariation u v r r s 6 := by
  intro f _ a b y z hx hp hy hm
  have hn : r ≠ 0 := by intro hz; norm_num [hz] at hr
  have hb : b = (1+(f.order:ℂ))*a := by
    apply mul_left_cancel₀ hn
    linear_combination f.ric hx hp hy
  subst b
  let Z := env u r s f.order a y z
  have hh := (data f z hx hp hy hm).input
  have hv : ∀ e ∈ [pp₀,r₂,r₂,u₂ 44,u₂ 44], Packed.Rule.Holds e Z := by
    intro e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl|rfl
    · apply pp_ok
      exact (Indicial.d_val (u := u) (r := r) (a := a) (b := 0) (y := y) z f.order).trans hd
    · exact r_ok hr
    · exact r_ok hr
    · exact u_ok hs
    exact u_ok hs
  simp only [fracTests,Bool.and_eq_true_iff] at hg
  obtain ⟨⟨⟨hq,hc⟩,he⟩,ht⟩ := hg
  have hq' := hh.eval hq
  have hc' := hh.eval hc
  rw [u.four_rows.1.q,zero_div] at hq'
  rw [u.four_rows.1.c,zero_div] at hc'
  have h₁ := Integral.vanishes hv he (by
    rw [Form.val]
    exact mul_eq_zero_of_right _ (hq'.zero 1 (by simp [Probe.depth])))
  have h₂ := Integral.vanishes hv ht (by
    rw [Form.val]
    exact mul_eq_zero_of_right _ (hc'.zero 1 (by simp [Probe.depth])))
  have ht' : 0 < f.order := lt_of_le_of_lt (by positivity) f.bounds.1
  have h₃ : a = 0 ∧ y = 0 := by
    apply solve ht' hn hs
    · rw [← h₁]
      simp only [qTarget,quad,line,Form.sum,Form.prod,Form.sq,Indicial.R,Indicial.A,
        Indicial.T,Indicial.Y,U,Form.val,Z,env,Indicial.env]
      unfold qa qy
      norm_num
      ring
    rw [← h₂]
    simp only [cTarget,fourth,third,Form.sum,Form.prod,Form.sq,Form.cube,Indicial.R,Indicial.A,
      Indicial.T,Indicial.Y,U,Form.val,Z,env,Indicial.env]
    unfold ca cy
    norm_num
    ring
  exact ⟨h₃.1,by rw [h₃.1,mul_zero],h₃.2⟩

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
