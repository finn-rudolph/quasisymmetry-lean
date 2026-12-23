module

public import QS.Lib.ClockCurveBranchApply
public import QS.Lib.ClockCurveBranchInput
public import QS.Lib.ClockCurveBranchShort
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Read back the small coefficient tests. The larger checks for P, M
and N are arguments here so the algebra can be verified independently. -/

@[expose] public section
namespace QS.ClockCurve.Curve.Branch

open ActiveClock Slice.Lift RowLift
open scoped ComplexConjugate

namespace Check

structure Guards : Prop where
  q : verified data 2 jet_Q2_0 = true
  c : verified data 3 jet_C_0 = true
  m : verified data 2 jet_M_0 = true
  n : verified data 4 jet_N_0 = true

structure EndTests : Prop extends Guards where
  P : eqn at2 resonant combo quadratic = true
  M : eqn late frac (mul 8 Check.m) (Form.times (.num (-27)) hm) = true
  N : eqn late frac (mul 16 nRow) (Form.prod [.num 3,.v 39,hn]) = true

variable {z : Point} (g : Guards) (h : z.Rows)
include g h

theorem rowQ : Packed.Gives z.env q 0 := h _ _ g.q z.u.four_rows.1.q
theorem rowC : Packed.Gives z.env cRow 0 := by
  have he := (Packed.var z.env 2).mul (h _ _ g.c z.u.four_rows.1.c)
  rw [mul_zero] at he
  exact he
theorem rowM : Packed.Gives z.env m 0 := h _ _ g.m z.u.four_rows.1.m
theorem rowN : Packed.Gives z.env nRow 0 := by
  have he := (Packed.var z.env 2).mul (h _ _ g.n z.u.four_rows.2)
  rw [mul_zero] at he
  exact he

theorem combine : Packed.Gives z.env combo 0 := by
  have he := (mult (rowQ g h) 1016).add ((mult (rowC g h) (-56)).add
    ((mult (rowM g h) 4).add ((Packed.var z.env 39).neg.mul (rowN g h))))
  rw [mul_zero,add_zero,add_zero,add_zero] at he
  exact he

end Check

noncomputable section

def offset (u : Curve) :=
  (216*Complex.I*u.d.profiles.b 3 1 - 504*Complex.I*u.d.profiles.b 1 3 +
    240*u.W^2 - 1584*u.W + 384*u.d.profiles.b 2 2 - 576*u.d.profiles.b 0 4 +
    48*u.d.profiles.pp2 + 2112*u.d.profiles.b 1 2 + 5792)/24

namespace Has

open Check

variable {z : Point} {w : EndPlace z.u} {B : Base w} {l : Layer B} (h : Has z l)
include h

theorem quadratic (checks : EndTests) (hs : z.s = 2) (hd : z.δ = 1) (hc : z.χ = 0)
    (hg : z.u.g = -1) (hp : z.u.d₀ = 26/3) :
    62*z.L^2 + (44*z.u.W-164)*z.L + offset z.u = 0 := by
  have hr : conj z.u.g = z.u.g := by rw [hg,map_neg,map_one]
  have he := apply_eq h hr (valid2 hs hd hc) (validP hg hp)
    (combine checks.toGuards h.rows) checks.P
  norm_num [Check.quadratic,Check.constant,Form.sum,Form.sq,Form.prod,Form.val,
    Slice.Lift.J,L,W,Point.env,PressureRowModel.vars] at he
  unfold offset
  linear_combination he/24

theorem middle_zero (checks : Guards) (hg : z.u.g = -1/4) (hd : z.δ = 0) (hc : z.χ = 0)
    (hn : z.s ≠ 2) (hn' : 2*z.s-3 ≠ 0) (hn'' : z.s-3 ≠ 0) (hn₀ : z.s ≠ 0) :
    z.x = 0 ∧ z.k = 0 ∧ z.y = 0 := by
  have hx : z.x = 0 := (mul_eq_zero.mp (show (z.s-2)*z.x = 0 by
    simpa only [hc,mul_zero,add_zero] using h.riccati)).resolve_left (sub_ne_zero.mpr hn)
  have hr : conj z.u.g = z.u.g := by rw [hg,map_div₀,map_neg,map_one,map_ofNat]
  have hp := validI hd hc hx
  have hq := apply_eq h hr hp (validF hg) (mult (rowQ checks h.rows) 4) midQ
  have he := apply_eq h hr hp (validF hg) (mult (rowC checks h.rows) 16) midC
  norm_num [mq,mc,Form.sum,Form.sq,Form.prod,Form.val,neg,U,V,s,Point.env] at hq he
  have hk : z.k = z.y := by
    simp only [← sub_eq_add_neg] at hq
    exact sub_eq_zero.mp ((hq.resolve_left hn').resolve_left hn'')
  have hy : z.y = 0 := by
    rw [hk] at he
    apply mul_left_cancel₀ (mul_ne_zero hn₀ hn')
    linear_combination -he/9
  exact ⟨hx,hk.trans hy,hy⟩

theorem fifth (checks : Guards) (hg : z.u.g = -1/4) (hs : z.s = 5/2)
    (hd : z.δ = 0) (hc : z.χ = 1) :
    z.x = -8 ∧ z.k = 24*z.u.W/5+5*z.L-32*z.u.d₀/5+317/30 ∧
    z.y = 24*z.u.W/5+12*z.L-12*z.u.d₀/5-164/15 := by
  have hx : z.x = -8 := by
    have hh := h.riccati
    rw [hs,hc] at hh
    linear_combination 2*hh
  have hr : conj z.u.g = z.u.g := by rw [hg,map_div₀,map_neg,map_one,map_ofNat]
  have hp := valid5 hs hd hc hx
  have eq := apply_eq h hr hp (validF hg) (mult (rowQ checks h.rows) 8) halfQ
  have ec := apply_eq h hr hp (validF hg) (mult (rowC checks h.rows) 16) halfC
  norm_num [hq,Check.hc,Form.sum,Form.val,L,W,U,V,d₀,Point.env] at eq ec
  refine ⟨hx,?_,?_⟩
  · linear_combination -ec/45 - 11*eq/30
  · linear_combination -ec/45 + 2*eq/15

theorem late_rows (checks : EndTests) (hg : z.u.g = -1/4) (hs : z.s = 5/2)
    (hd : z.δ = 0) (hc : z.χ = 1) :
    12*z.u.W+10*z.L-7*z.u.d₀-2 = 0 ∧ 108*z.u.W+6*z.L+33*z.u.d₀+80 = 0 := by
  obtain ⟨hx,hu,hv⟩ := h.fifth checks.toGuards hg hs hd hc
  have hp := validL (valid5 hs hd hc hx) hu hv
  have hr : conj z.u.g = z.u.g := by rw [hg,map_div₀,map_neg,map_one,map_ofNat]
  have em := apply_eq h hr hp (validF hg) (mult (rowM checks.toGuards h.rows) 8) checks.M
  have en := apply_eq h hr hp (validF hg) (mult (rowN checks.toGuards h.rows) 16) checks.N
  norm_num [hm,Check.hn,Form.sum,Form.prod,Form.val,L,W,d₀,Slice.Lift.J,Point.env] at em en
  constructor
  · linear_combination em
  linear_combination en

end Has
end
end QS.ClockCurve.Curve.Branch
