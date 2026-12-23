module

public import QS.Lib.ClockLeadingMatchInput
public import QS.Lib.ClockLeadingMatchResidue
public import QS.Lib.ClockEndBalanceRatesOrigin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-! Specialize the residue calculation to the actual curve. The lower equations in the fast case
omit the cubic slots. Here the two cosine limits are given, and the pole of z fixes both
sines. -/

@[expose] public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Rates PressurePlace.DiskWeight Cap.Boundary Slice.Lift LaurentSeries

noncomputable section

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a l m : ℂ} {fast : Bool}

def point (w : EndPlace u) (fast : Bool) (s : ℚ) (t a l m : ℂ) : Point :=
  ⟨u,if fast then .fast else .bounded,w.index u.k,s,if fast then w.index u.k else 0,t,a,0,
    if fast then 0 else l,if fast then 0 else m⟩

def env (w : EndPlace u) (fast : Bool) (s : ℚ) (t a l m : ℂ) (i : ℕ) : ℂ :=
  if i = 46 then l else if i = 47 then m else if i = 48 then u.d.profiles.b 4 0
  else (point w fast s t a l m).env i

structure Data (w : EndPlace u) (fast : Bool) (s : ℚ) (t a l m : ℂ) : Prop where
  fit : (point w fast s t a l m).Fits w
  second : ¬u.present 2 2
  first : fast = true → ¬u.present 1 1 ∧ a = 0
  one : AtValue w (u.cosMode 3 1/u.k^4) (Complex.I*(u.n^3*l))
  three : AtValue w (u.cosMode 3 3/u.k^4) (Complex.I*(u.n^3*m))
  half : a ≠ 0 → s = -1 ∧ 2*w.index u.k = 1
  rate : fast = true → 9*(w.index u.k:ℂ)*s+2*t^2-4 = 0

theorem sine {j i d p : ℕ} (hk : w.o u.k < 0) (hj : j ≤ 4) (hi : TransportPairs.slot j i)
    (ha : AtValue w (u.cosMode j i/u.k^d) (Complex.I*(u.n^p*a))) :
    AtValue w (u.sinMode j i/u.k^d) (u.n^p*a) := by
  obtain ⟨b,hb,hb',_⟩ := w.mode_value hk hj hi ha.regular
  rw [hb.unique ha,show -Complex.I*(Complex.I*(u.n^p*a)) = u.n^p*a by
    linear_combination -(u.n^p*a)*Complex.I_sq] at hb'
  exact hb'

private theorem divide {i : ℕ} (hi : 2 ≤ i) :
    scaled (weights fast) u.k⁻¹ (entries u) i = entries u i/u.k^grade (weights fast) i := by
  rw [scaled,ite_eq_right (by omega),mul_one,inv_pow,mul_comm,div_eq_mul_inv]

private theorem low_scale (w : EndPlace u) (fast : Bool) (s : ℚ) (t a l m : ℂ) {i : ℕ}
    (hi : i < 21) (hf : fast = true → i < 19) :
    scaled (weights fast) u.k⁻¹ (entries u) i =
      (point w fast s t a l m).divide i (jetVars u.d u.s i) := by
  by_cases h : i < 2
  · interval_cases i
    · change u.k⁻¹^1*1*u.k = u.k/u.k
      rw [pow_one,mul_one,mul_comm,div_eq_mul_inv]
    · change u.k⁻¹^0*(u.k⁻¹)⁻¹*jetVars u.d u.s 1 = jetVars u.d u.s 1*u.k
      rw [pow_zero,one_mul,inv_inv,mul_comm]
  rw [divide (by omega),entries,ite_eq_left (by omega),Point.divide,ite_eq_right (by omega),
    ite_eq_right (by omega)]
  by_cases h₁ : i < 12
  · rw [ite_eq_left h₁,show grade (weights fast) i = 0 by
      interval_cases i <;> cases fast <;> rfl,pow_zero,div_one]
  rw [ite_eq_right h₁]
  by_cases h₂ : i < 19
  · rw [ite_eq_left h₂]
    cases fast
    · rw [show grade (weights false) i = 0 by interval_cases i <;> rfl,pow_zero]; rfl
    · rw [show grade (weights true) i = 1 by interval_cases i <;> rfl,pow_one]; rfl
  have he : fast = false := by cases fast <;> simp_all
  rw [ite_eq_right h₂,ite_eq_left hi,he,show grade (weights false) i = 2 by
    interval_cases i <;> rfl]
  rfl

namespace Data

variable (f : Data w fast s t a l m)
include f

theorem low {i : ℕ} (hi : i < 21) (hf : fast = true → i < 19) :
    AtValue w (scaled (weights fast) u.k⁻¹ (entries u) i) ((src fast i).val (env w fast s t a l m)) := by
  have hh := Point.slots f.fit i (by omega)
  rw [Point.jets_eq _ (by omega)] at hh
  rw [low_scale w fast s t a l m hi hf]
  have hv : (src fast i).val (env w fast s t a l m) =
      ((point w fast s t a l m).d.src i).val (point w fast s t a l m).env := by
    interval_cases i <;> cases fast <;> rfl
  rw [hv]
  exact hh

theorem lower_pairs {i : ℕ} (hi : 19 ≤ i) (hi' : i < 23) (hf : i < 21 → fast = true) :
    AtValue w (scaled (weights fast) u.k⁻¹ (entries u) i) ((src fast i).val (env w fast s t a l m)) := by
  rw [divide (by omega)]
  have he : entries u i = 0 := by
    by_cases hj : i < 21
    · have h := inactive_zero u.hr u.hs (by decide : 1 ≤ 4)
        (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) (f.first (hf hj)).1
      interval_cases i
      · exact h.1
      · exact h.2
    have h := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) f.second
    interval_cases i
    · exact h.1
    · exact h.2
  have hz : (src fast i).val (env w fast s t a l m) = 0 := by
    by_cases hj : i < 21
    · have ha := (f.first (hf hj)).2
      interval_cases i
      · rw [show src fast 19 = .times Slice.Lift.J (arc 1 Cap.Boundary.A) from rfl,
          Form.val,arc,Form.val,Cap.raised_val]
        change Complex.I*(u.n^1*a) = 0
        rw [ha,mul_zero,mul_zero]
      · rw [show src fast 20 = arc 1 Cap.Boundary.A from rfl,arc,Form.val,Cap.raised_val]
        change u.n^1*a = 0
        rw [ha,mul_zero]
    interval_cases i <;> change ((1:ℤ):ℂ)+((-1:ℤ):ℂ) = 0 <;> norm_num
  rw [he,zero_div,hz]
  simpa only [map_zero] using AtValue.fixed w 0

theorem slots : Slots w fast (env w fast s t a l m) (entries u) := by
  have hk : w.o u.k < 0 := f.fit.signed.hk
  intro i hi
  by_cases h : i < 23
  · by_cases hf : i < 21 ∧ (fast = true → i < 19)
    · exact f.low hf.1 hf.2
    exact f.lower_pairs (by by_contra he; exact hf ⟨by omega,fun _ => by omega⟩) h
      (fun he => by cases fast <;> simp_all)
  rw [divide (by omega)]
  by_cases ht : i = 23 ∨ i = 24 ∨ i = 40 ∨ i = 41
  · rcases ht with rfl|rfl|rfl|rfl
    · rw [show src fast 23 = .times Slice.Lift.J (arc 3 Rates.U) from rfl,
        Form.val,arc,Form.val,Cap.raised_val]
      exact f.one
    · rw [show src fast 24 = .times Slice.Lift.J (arc 3 Rates.V) from rfl,
        Form.val,arc,Form.val,Cap.raised_val]
      exact f.three
    · rw [show src fast 40 = arc 3 Rates.U from rfl,arc,Form.val,Cap.raised_val]
      exact sine hk (by decide : 3 ≤ 4) (by unfold TransportPairs.slot; decide :
        TransportPairs.slot 3 1) f.one
    · rw [show src fast 41 = arc 3 Rates.V from rfl,arc,Form.val,Cap.raised_val]
      exact sine hk (by decide : 3 ≤ 4) (by unfold TransportPairs.slot; decide :
        TransportPairs.slot 3 3) f.three
  by_cases hy : i = 43
  · subst i
    have hs := f.fit.spin 7
    cases fast
    · rw [show grade (weights false) 43 = 0 from rfl,pow_zero]
      exact hs
    · rw [show grade (weights true) 43 = 1 from rfl,pow_one]
      exact hs
  have hi' : grade (weights fast) i = 0 := by
    interval_cases i <;> first | omega | (cases fast <;> rfl)
  rw [hi',pow_zero,div_one]
  by_cases hx : i = 42
  · subst i
    have he := (f.fit.signed.hp.constant_iter 7 u.state.2.2.2.2.1)
    rw [ite_eq_right (by decide)] at he
    change AtValue w _ (((1:ℤ):ℂ)+((-1:ℤ):ℂ))
    rw [Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
    exact he
  suffices he : entries u i = c ((src fast i).val (env w fast s t a l m)) by
    rw [he]
    exact AtValue.fixed w _
  interval_cases i <;> first | omega | rfl | exact ActiveClock.taylor_const _ _

end Data

end

end QS.ClockCurve.Curve.LeadingMatch
