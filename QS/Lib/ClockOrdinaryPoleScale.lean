module

public import QS.Lib.ClockOrdinaryPoleOrder
public import QS.Lib.ClockEndBalancePlug
public import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The three scales are k, a speed A and a spin bound T. Dividing a
slot by its scale also divides its j-th derivative by A^j. The same
calculation handles equality of any two scales. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

abbrev Degree := ℤ × ℤ × ℤ

structure Frame where
  k : Ser
  A : Ser
  T : Ser
  nk : k ≠ 0
  na : A ≠ 0
  nt : T ≠ 0

def degree (i : ℕ) : Degree :=
  if i = 0 then (1,0,0) else if i = 1 then (-1,0,0) else
  if i < 4 then 0 else if i = 4 then (0,1,0) else
  if i < 12 then (0,(i-5:ℕ)+1,0) else if i < 19 then (0,(i-12:ℕ),1) else 0

def weight (m : ℕ) : ℕ → Degree
  | 0 => 0
  | i+1 => weight m i + digit m i • degree i

namespace Frame

variable (s : Frame)

def unit (e : Degree) : Ser := s.k^e.1 * s.A^e.2.1 * s.T^e.2.2
def scaled (x : ℕ → Ser) (i : ℕ) := x i / s.unit (degree i)

theorem unit_ne (e : Degree) : s.unit e ≠ 0 :=
  mul_ne_zero (mul_ne_zero (zpow_ne_zero _ s.nk) (zpow_ne_zero _ s.na)) (zpow_ne_zero _ s.nt)

theorem unit_zero : s.unit 0 = 1 := by simp [unit]

theorem unit_add (d e : Degree) : s.unit (d+e) = s.unit d * s.unit e := by
  simp only [unit,Prod.fst_add,Prod.snd_add,zpow_add₀ s.nk,zpow_add₀ s.na,zpow_add₀ s.nt]
  ring

theorem unit_sub (d e : Degree) : s.unit (d-e) = s.unit d / s.unit e := by
  rw [eq_div_iff (s.unit_ne _),← unit_add,sub_add_cancel]

theorem unit_mul (d : Degree) (n : ℕ) : s.unit (n • d) = s.unit d ^ n := by
  induction n with
  | zero => rw [zero_smul,unit_zero,pow_zero]
  | succ n ih => rw [succ_nsmul,unit_add,ih,pow_succ]

theorem mono (x : ℕ → Ser) {m : ℕ} (hm : m < 256^39) :
    Cert.mono x m = s.unit (weight m 39) * Cert.mono (s.scaled x) m := by
  rw [Slice.mono_short x hm,Slice.mono_short _ hm]
  generalize (39:ℕ) = j
  induction j with
  | zero => simp [weight,unit_zero]
  | succ j ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ,weight,unit_add,unit_mul,ih,
      scaled,div_pow]
    have hn := s.unit_ne (degree j)
    field_simp

end Frame

variable {u : Curve} {v : Place} {x y A : Ser} {a b d : ℂ} (h : OrdinaryPole u v)

theorem one (v : Place) : Near v 1 1 := by simpa only [map_one] using Near.const v 1

theorem power (hx : Near v x a) (n : ℕ) : Near v (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one v
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hx

theorem ratio (hx : Near v x a) (hy : Near v y b) (hb : b ≠ 0) : Near v (x/y) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact hx.mul (hy.inv hb)

theorem rat (v : Place) (r : ℚ) : Near v (r:Ser) (r:ℂ) := by
  simpa only [map_ratCast] using Near.const v (r:ℂ)

theorem rate_mul (v : Place) (u : Curve) (hx : x ≠ 0) (hy : y ≠ 0) :
    rate u v (x*y) = rate u v x + rate u v y := by
  rw [rate,rate,rate,v.law.mul _ _ hx hy,add_div]

theorem mem_iter (hx : x ∈ u.E) (n : ℕ) : (derivative ℂ)^[n] x ∈ u.E := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact u.E_closed _ ih

def rising (r b : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => rising r b i * (r + i*b)

include h

theorem rate_k : rate u v u.k = 1 := div_self h.pole.ne

theorem deriv_ratio (hx : x ∈ u.E) (hy : y ∈ u.E) (hn : y ≠ 0)
    (ht : Near v (x/y) a) :
    Near v (derivative ℂ x/y/u.P) (a*rate u v y) := by
  have hd := Near.zero.mpr (h.D_small (div_mem hx hy) ht.reg)
  convert hd.add (ht.mul (h.log hy hn)) using 1
  · rw [div_eq_mul_inv x y,derivative_mul,derivative_inv hn]
    field_simp
    ring
  · rw [zero_add]

theorem iter (hx : x ∈ u.E) (hy : y ∈ u.E) (hn : y ≠ 0)
    (ha : A ∈ u.E) (hn' : A ≠ 0) (hp : Near v (u.P/A) b) (ht : Near v (x/y) a) (i : ℕ) :
    Near v ((derivative ℂ)^[i] x/(y*A^i))
      (a*rising (rate u v y*b) (rate u v A*b) i) := by
  induction i with
  | zero => simpa only [Function.iterate_zero_apply,pow_zero,mul_one,rising] using ht
  | succ i ih =>
    have hh := (h.deriv_ratio (mem_iter hx i) (mul_mem hy (pow_mem ha i))
      (mul_ne_zero hn (pow_ne_zero _ hn')) ih).mul hp
    rw [Function.iterate_succ_apply',pow_succ,rising]
    convert hh using 1
    · have hP := nP u
      field_simp
    · rw [rate_mul v u hn (pow_ne_zero _ hn'),show rate u v (A^i) = i*rate u v A by
        rw [rate,rate,v.law.pow hn',mul_div_assoc]]
      push_cast
      ring

/-- All mode and profile slots have a finite limit. -/
theorem tails :
    ∃ Z : ℕ → ℂ, (∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (Z i)) ∧
      ∀ i, 25 ≤ i → Z i = (PressureRowModel.vars u.d i u.s : ℂ) := by
  have modes (j m : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
      (∃ a, Near v (u.cosMode j m) a) ∧ (∃ b, Near v (u.sinMode j m) b) :=
    ⟨h.value (u.modes hj hm).1 (h.mode j m hj hm).1,
      h.value (u.modes hj hm).2 (h.mode j m hj hm).2⟩
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := modes 1 1 (by decide) (by unfold TransportPairs.slot; decide)
  obtain ⟨⟨g,hg⟩,⟨j,hj⟩⟩ := modes 2 2 (by decide) (by unfold TransportPairs.slot; decide)
  obtain ⟨d,hd⟩ := (modes 3 1 (by decide) (by unfold TransportPairs.slot; decide)).1
  obtain ⟨e,he⟩ := (modes 3 3 (by decide) (by unfold TransportPairs.slot; decide)).1
  refine ⟨fun i => if i < 25 then
    (if i = 19 then a else if i = 20 then b else if i = 21 then g else if i = 22 then j
    else if i = 23 then d else e) else (PressureRowModel.vars u.d i u.s : ℂ),?_,
    fun i hi => ite_eq_right (by omega)⟩
  intro i hi hj'
  by_cases hk : i < 25
  · interval_cases i
    · exact ha
    · exact hb
    · exact hg
    · exact hj
    · exact hd
    · exact he
  simp only [ite_eq_right hk]
  have hc : jetVars u.d u.s i = c (PressureRowModel.vars u.d i u.s) := by
    interval_cases i <;> exact taylor_const _ _
  rw [hc]
  exact Near.const _ _
end

end QS.ClockCurve.Curve.OrdinaryPole
