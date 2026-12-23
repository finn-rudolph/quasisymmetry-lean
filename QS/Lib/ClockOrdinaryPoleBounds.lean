module

public import QS.Lib.ClockOrdinaryPoleLeading
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Initial bounds without eliminating the spin. On the chart T=Y
where Y dominates both k and A, subtract the leading Q equation from
the leading C equation and use Riccati. This rules out that entire
region, including the tie Y of order k² P². -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

variable {u : Curve} {v : Place} (h : OrdinaryPole u v) {A f y : Ser} {x p e : ℂ}

theorem large (hn : f ∉ v.reg) : f ≠ 0 ∧ v.o f < 0 :=
  ⟨fun hz => hn (Or.inl hz),lt_of_not_ge fun ho => hn (Or.inr ho)⟩

theorem flip (hn : f/y ∉ v.reg) : v.small (y/f) := by
  simpa only [inv_div] using v.small_inv (large hn).2

theorem less (hy : y ≠ 0) (ho : v.o y < v.o f) : v.small (f/y) := by
  by_cases hn : f = 0
  · rw [hn,zero_div]; exact Or.inl rfl
  exact Or.inr (by rw [v.law.div hn hy]; exact sub_pos.mpr ho)

theorem bounded (hy : y ≠ 0) (ho : v.o y ≤ v.o f) : f/y ∈ v.reg := by
  by_cases hn : f = 0
  · rw [hn,zero_div]; exact Or.inl rfl
  exact Or.inr (by rw [v.law.div hn hy]; exact sub_nonneg.mpr ho)

theorem self (v : Place) (hn : f ≠ 0) : Near v (f/f) 1 := by rw [div_self hn]; exact one v

include h

theorem ric (ha : A ∈ u.E) (hn : A ≠ 0) (hs : v.small A⁻¹)
    (hx : Near v (u.x/A) x) (hp : Near v (u.P/A) p) :
    Near v (u.Y/u.k^2/A^2) ((x*rate u v A*p-x^2)/(2*u.n)) := by
  have hd := (h.deriv_ratio u.state.2.2.2.1 ha hn hx).mul hp
  have hi := v.small_inv h.pole
  have hh : v.small (c u.n^2 * (1-u.K⁻¹^2)/A^2) := by
    have hu : u.K⁻¹ ∈ v.reg := by rw [Curve.K,← inv_pow]; exact v.reg.pow_mem hi.regular _
    rw [div_eq_mul_inv,← inv_pow,pow_two A⁻¹,mul_comm]
    exact (hs.mul hs.regular).mul (v.reg.mul_mem (v.reg.pow_mem (v.const _) _)
      (v.reg.sub_mem v.reg.one_mem (v.reg.pow_mem hu _)))
  have ht := ratio ((hd.sub hx.sq).sub (Near.zero.mpr hh)) (Near.const v (2*u.n))
    (mul_ne_zero two_ne_zero u.nn)
  rw [sub_zero] at ht
  convert ht using 1
  rw [u.Dx,map_mul,map_ofNat,Curve.K]
  have hk := u.nk
  have hP := nP u
  have hN := u.cn
  have h₂ := two_ne
  field_simp
  ring

theorem high (ha : A ∈ u.E) (hn : A ≠ 0) (hs : v.small A⁻¹)
    (hx : Near v (u.x/A) x) (hp : Near v (u.P/A) p)
    (hy : u.Y ≠ 0) (hk : v.small (u.k/u.Y)) (hr : v.small (A/u.Y)) :
    let a : ℂ := rate u v u.Y*p
    let b : ℂ := rate u v A*p
    40*a^2 - 40*p*a + 20*a*b - 50*a*x - 10*p*x - 15*b*x + 5*x^2 = 0 ∧
      x*(13*a+5*b) = 0 := by
  let a : ℂ := rate u v u.Y*p
  let b : ℂ := rate u v A*p
  let E := (x*rate u v A*p-x^2)/(2*u.n)
  have he : 2*u.n*E = x*b-x^2 := by
    rw [show x*b = x*rate u v A*p by unfold b; ring]
    exact mul_div_cancel₀ _ (mul_ne_zero two_ne_zero u.nn)
  have g : Chart u v A u.Y ⟨0,0,E,x,p,1,a,b⟩ :=
    ⟨h,hn,hy,ha,u.state.2.2.2.2.2,hs,Near.zero.mpr hk,Near.zero.mpr hr,
      h.ric ha hn hs hx hp,hx,hp,self v hy,rfl,rfl⟩
  have q := g.Q_eq
  have c₀ := g.C_eq
  simp only [Values.Q,Values.C] at q c₀
  change 40*a^2 - 40*p*a + 20*a*b - 50*a*x - 10*p*x - 15*b*x + 5*x^2 = 0 ∧
    x*(13*a+5*b) = 0
  constructor
  · linear_combination 5*q/2 + 15*he
  · linear_combination q - c₀/12 - 5*he

theorem tilt : u.x/u.P ∈ v.reg := by
  by_contra he
  have hx := (div_ne_zero_iff.mp (large he).1).1
  have hp := Near.zero.mpr (flip he)
  have hk := v.small_inv h.pole
  have hs : v.small u.x⁻¹ := by
    simpa only [div_eq_mul_inv,inv_mul_cancel_left₀ (nP u)] using
      (v.small_inv h.P_pole).mul hp.reg
  have hh := h.ric u.state.2.2.2.1 hx hs (self v hx) hp
  have hn : ((1:ℂ)*rate u v u.x*0-1^2)/(2*u.n) ≠ 0 := by
    simp [u.nn]
  have hy := (Place.small.unit hh hn).1
  have hb := (hh.inv hn).reg
  have hy' := (div_ne_zero_iff.mp (div_ne_zero_iff.mp hy).1).1
  have h₁ : v.small (u.k/u.Y) := by
    convert ((hk.mul (v.reg.pow_mem hs.regular 2)).mul hb) using 1
    have hk' := u.nk
    field_simp
  have h₂ : v.small (u.x/u.Y) := by
    convert ((hs.mul (v.reg.pow_mem hk.regular 2)).mul hb) using 1
    have hk' := u.nk
    field_simp
  have ha := (h.high u.state.2.2.2.1 hx hs (self v hx) hp hy' h₁ h₂).1
  norm_num at ha

theorem spin : u.Y/u.k ∈ v.reg ∨ u.Y/u.P ∈ v.reg := by
  by_contra! hh
  have hy := (div_ne_zero_iff.mp (large hh.1).1).1
  have hyk := (large hh.1).2
  rw [v.law.div hy u.nk] at hyk
  have hs : 1 < rate u v u.Y := by
    rw [rate,lt_div_iff_of_neg h.pole]
    linarith
  obtain ⟨x,hx⟩ := h.value (div_mem u.state.2.2.2.1 (P_mem u)) h.tilt
  obtain ⟨hq,hc⟩ := h.high (P_mem u) (nP u) (v.small_inv h.P_pole) hx
    (self v (nP u)) hy (flip hh.1) (flip hh.2)
  simp only [mul_one] at hq hc
  have ht := h.positive
  unfold slope at ht
  have h₀ : 13*(rate u v u.Y:ℂ) + 5*(rate u v u.P:ℂ) ≠ 0 := by
    exact_mod_cast (show 13*rate u v u.Y + 5*rate u v u.P ≠ 0 by linarith)
  have he := (mul_eq_zero.mp hc).resolve_right h₀
  rw [he] at hq
  have hy₀ : (rate u v u.Y:ℂ) ≠ 0 := by exact_mod_cast (by linarith : rate u v u.Y ≠ 0)
  have ha : 2*(rate u v u.Y:ℂ) - 2 + rate u v u.P = 0 := by
    apply mul_left_cancel₀ hy₀
    linear_combination hq/20
  have hb : 2*rate u v u.Y - 2 + rate u v u.P = 0 := by exact_mod_cast ha
  linarith
end

end QS.ClockCurve.Curve.OrdinaryPole
