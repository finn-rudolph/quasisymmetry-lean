module

public import QS.Lib.ClockZeroPlaceOrder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Initial growth control. Work at a scale s smaller than K, first
with s = 1/x in case of faster tilt, then with s = t for a steep
logarithmic speed. The spin may initially be as large as K/s². -/

public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace

variable {u : Curve} {v : Place} {s : Ser} {x μ y b p : ℂ}

theorem scaled_D (w : Local u v) (hs : s ≠ 0) (ht : At v (s/w.t) μ)
    (hx : At v (u.x*s) x) : At v (derivative ℂ u.x * s^2) (x*μ) := by
  rw [pow_two]
  simpa only [one_mul] using w.step (mem_x u) hx ht (d := 1) (by
    intro hn hm
    rw [UnitPlace.Chart.wt,(unit_scaled hx hn).2,w.scale ht hs hm,
      neg_div,neg_neg,div_self w.pos.ne',Rat.cast_one])

theorem scaled_Y (w : Local u v) (hs : s ≠ 0) (ht : At v (s/w.t) μ)
    (hx : At v (u.x*s) x) (h : At v (s/u.K) b) :
    At v (u.Y * (s^2/u.K)) ((x*μ-x^2+u.n^2*b^2)/(2*u.n)) := by
  have hs' : At v s 0 := by
    simpa only [div_mul_cancel₀ _ w.nt,mul_zero] using ht.mul (At.zero.mpr w.st)
  have he := At.div (((scaled_D w hs ht hx).sub hx.sq).sub
    ((At.fixed v u.n).sq.mul (hs'.sq.sub h.sq)))
      ((scalar2 v).mul (At.fixed v u.n)) (mul_ne_zero two_ne_zero u.nn)
  convert he using 1
  · rw [u.Dx]
    have hn := u.cn
    have hk := u.nK
    have h₂ := two_ne
    field_simp
    ring
  ring

theorem high_rows (ch : Initial) (w : Local u v)
    (hs : s ≠ 0) (ht : At v (s/w.t) μ) (ho : v.o u.K < v.o s)
    (hx : At v (u.x*s) x) (hp : At v (u.p*s) p)
    (hy : At v (u.Y * (s^2/u.K)) y) (hn : y ≠ 0)
    (hb : b = (2-2*w.m)*μ) :
    -2*μ*b + 3*u.n*y + p*x + 4*p*b + x*b - 4*b^2 = 0 ∧
    -8*μ*b + 22*u.n*y + 4*p*x + 16*p*b + 5*x^2 + 17*x*b - 16*b^2 = 0 := by
  let l := w.scales hs w.nt
  have hd : l.atW dt = s := by simp [l,Local.scales,Scales.atW,dt]
  have hq : l.atW (-2,2,0) = s^2/u.K := by
    simp [l,Local.scales,Scales.atW,K,zpow_neg,div_eq_mul_inv,mul_comm]
  have hl : At v (l.atW dt/w.t) μ := hd.symm ▸ ht
  have hrate : Rate w.toChart l (-2,2,0) μ b := by
    rw [Rate,hb]
    by_cases hm : μ = 0
    · simp [hm]
    have he : (w.m:ℂ)*w.θ = v.o u.k := by exact_mod_cast w.mθ
    change ((((-2:ℤ):ℚ)*v.o u.k + (2:ℤ)*v.o s + (0:ℤ)*v.o w.t : ℚ):ℂ)*μ = _
    rw [w.scale ht hs hm]
    push_cast
    rw [← he]
    ring
  obtain ⟨z,f,h2,h3⟩ := raw_frame w.toChart
  have h23 : z 2*z 3 = 1 := by rw [h2,h3,mul_inv_cancel₀ u.nn]
  have H : Slots l v high (jetVars u.d u.s) (vals z x p y μ μ b) :=
    f.slots w.toChart rfl hl (w.base_rate hl) hrate
      (X := dt) (by rwa [hd]) (by rwa [hd]) (by rwa [hq])
  have eq := direct_ok ch.highQ u.four_rows.1.q (w.steep_cone hs ho) H h23
  have ec := direct_ok ch.highC u.four_rows.1.c (w.steep_cone hs ho) H h23
  norm_num [spinQ,spinC,prod,sum,List.foldr,Code.sq,cube,Face.power,num,Code.n,Code.μ,Code.X,Code.P,Code.Q,Code.B,
    Formula.val,Face.zeroF,params,h2,hn] at eq ec
  exact ⟨by linear_combination eq,by linear_combination ec⟩

namespace Local

variable (w : Local u v)

theorem speed (ht : At v (s/w.t) μ) :
    At v (u.P*s) (-(w.m:ℂ)*μ) := by
  convert w.tP.mul ht using 1
  have hn := w.nt
  field_simp

theorem high_limit (ch : Initial) (hs : s ≠ 0) (ht : At v (s/w.t) μ)
    (ho : v.o u.K < v.o s) (hx : At v (u.x*s) x) :
    x = 0 ∨ x = μ := by
  have hp := (w.speed ht).add hx
  rw [← add_mul,← u.pn] at hp
  have hy := scaled_Y w hs ht hx (At.zero.mpr (div_small u.nK ho))
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at hy
  by_cases hn : (x*μ-x^2)/(2*u.n) = 0
  · have he := (div_eq_zero_iff.mp hn).resolve_right (mul_ne_zero two_ne_zero u.nn)
    rw [pow_two,← mul_sub] at he
    exact (mul_eq_zero.mp he).imp id (fun h => (sub_eq_zero.mp h).symm)
  obtain ⟨eq,ec⟩ := high_rows ch w hs ht ho hx hp hy hn rfl
  have hr := div_mul_cancel₀ (x*μ-x^2) (mul_ne_zero two_ne_zero u.nn)
  by_cases hm : μ = 0
  · left
    apply sq_eq_zero_iff.mp
    rw [hm] at eq hr
    linear_combination 3*hr - 2*eq
  have ho' := w.scale ht hs hm
  have hm' : w.m < 1 / 2 := by
    rw [ord_K,ho'] at ho
    apply (div_lt_iff₀ w.pos).mpr
    linarith
  have hu : (31:ℂ) - 26*w.m ≠ 0 := by
    exact_mod_cast (show (31:ℚ) - 26*w.m ≠ 0 by linarith)
  left
  apply mul_left_cancel₀ (mul_ne_zero hu hm)
  linear_combination ec - 4*eq - 5*hr

/-- Faster than both the derivative and 1/K is impossible. -/
theorem grow (ch : Initial) (hs : s ≠ 0) (ht : w.θ ≤ v.o s) (ho : v.o u.K ≤ v.o s) :
    u.x*s ∈ v.reg := by
  by_contra h
  obtain ⟨hn,hh⟩ := pole h
  obtain ⟨hx,_⟩ := mul_ne_zero_iff.mp hn
  rw [v.law.mul _ _ hx hs] at hh
  have hi : v.o u.x⁻¹ = -v.o u.x := v.law.inv hx
  have hx' : At v (u.x*u.x⁻¹) 1 := at_self v hx
  have ht' : At v (u.x⁻¹/w.t) 0 :=
    At.zero.mpr (div_small w.nt (by rw [w.ot]; linarith))
  rcases w.high_limit ch (inv_ne_zero hx) ht' (by linarith) hx' with h|h <;> exact one_ne_zero h

end Local

end QS.ClockCurve.Curve.ZeroPlace
