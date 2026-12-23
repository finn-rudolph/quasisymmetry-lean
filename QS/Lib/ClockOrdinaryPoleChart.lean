module

public import QS.Lib.ClockOrdinaryPoleFace
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! The residues of all jets depend on only two growth rates, b for
the speed scale and a for the spin scale. The phase values need only
exist for these initial equations. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

structure Values where
  K : ℂ
  R : ℂ
  E : ℂ
  X : ℂ
  P : ℂ
  Y : ℂ
  a : ℂ
  b : ℂ

namespace Values

def env (w : Values) (u : Curve) (Z : ℕ → ℂ) (i : ℕ) :=
  if i = 2 then u.n else if i = 3 then u.n⁻¹ else if i < 39 then Z i else
  if i = 39 then w.K else if i = 40 then w.R else if i = 41 then w.E else
  if i = 42 then w.X else if i = 43 then w.P else if i = 44 then w.Y else
  if i = 45 then w.a else w.b

end Values

namespace Code
open Form

def K := v 39
def R := v 40
def E := v 41
def X := v 42
def P := v 43
def Y := v 44
def a := v 45
def b := v 46
def d := sum [num 2,times (num (-4)) (v 25),times (num 2) (v 27),times (num (-1)) (v 37)]

def jump (r t : Form) : ℕ → Form
  | 0 => num 1
  | i+1 => times (jump r t i) (Form.plus r (times (num i) t))

theorem jump_val (Z : ℕ → ℂ) (r t : Form) (i : ℕ) :
    (jump r t i).val Z = rising (r.val Z) (t.val Z) i := by
  induction i with
  | zero => simp [jump,rising,Form.val]
  | succ i ih => rw [jump,rising,Form.val,ih,Form.val,Form.val,Form.val,Int.cast_natCast]

def slot (i : ℕ) :=
  if i < 2 then num 1 else if i < 4 then v i else if i = 4 then X else
  if i < 12 then times (Form.plus P X) (jump b b (i-5)) else
  if i < 19 then times Y (jump a b (i-12)) else v i

def test (tied : Bool) (p q : ℤ) : Test := ⟨tied,(0,p,q),K,R,E,slot⟩

end Code

structure Chart (u : Curve) (v : Place) (A T : Ser) (w : Values) : Prop
    extends OrdinaryPole u v where
  na : A ≠ 0
  nt : T ≠ 0
  ma : A ∈ u.E
  mt : T ∈ u.E
  fast : v.small A⁻¹
  K : Near v (u.k/T) w.K
  R : Near v (A/T) w.R
  E : Near v (T/u.k^2/A^2) w.E
  X : Near v (u.x/A) w.X
  P : Near v (u.P/A) w.P
  Y : Near v (u.Y/T) w.Y
  a : rate u v T * w.P = w.a
  b : rate u v A * w.P = w.b

namespace Chart

variable {u : Curve} {v : Place} {A T : Ser} {w : Values} (h : Chart u v A T w)

def frame (h : Chart u v A T w) : Frame := ⟨u.k,A,T,u.nk,h.na,h.nt⟩

include h

theorem p : Near v (u.p/A) (w.P+w.X) := by
  rw [u.pn,add_div]; exact h.P.add h.X

theorem slots (Z : ℕ → ℂ)
    (hz : ∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (Z i)) (i : ℕ) (hi : i < 39) :
    Near v (h.frame.scaled (jetVars u.d u.s) i) ((Code.slot i).val (w.env u Z)) := by
  rw [Frame.scaled]
  by_cases h₀ : i < 5
  · interval_cases i
    · change Near v (u.k/h.frame.unit (1,0,0)) ((1:ℤ):ℂ)
      simpa only [frame,Frame.unit,zpow_one,zpow_zero,mul_one,div_self u.nk,Int.cast_one] using
        one v
    · rw [jet_k_inv u.hr u.hs]
      change Near v (u.k⁻¹/h.frame.unit (-1,0,0)) ((1:ℤ):ℂ)
      simpa only [frame,Frame.unit,zpow_one,zpow_zero,zpow_neg,mul_one,
        div_self (inv_ne_zero u.nk),Int.cast_one] using one v
    · rw [jet_n,show degree 2 = 0 from rfl,Frame.unit_zero,div_one]
      exact Near.const v u.n
    · have he : jetVars u.d u.s 3 = c u.n⁻¹ := by
        change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
        rw [taylor_const,Complex.ofReal_inv]
        rfl
      rw [he,show degree 3 = 0 from rfl,Frame.unit_zero,div_one]
      exact Near.const v u.n⁻¹
    · rw [show degree 4 = (0,1,0) from rfl,Frame.unit,zpow_zero,zpow_one,zpow_zero,one_mul,mul_one]
      exact h.X
  by_cases h₁ : i < 12
  · have he := jet_p u.d u.s (i-5) (by omega)
    rw [show 5+(i-5) = i by omega] at he
    have hh := h.iter u.state.2.2.2.2.1 h.ma h.na h.ma h.na h.P h.p (i-5)
    rw [h.b] at hh
    rw [he,← Tilt.taylor_iter,show degree i = ((0,((i-5:ℕ):ℤ)+1,0) : Degree) by
      unfold degree; split_ifs <;> first | rfl | omega,
      Frame.unit,zpow_zero,zpow_add₀ h.frame.na,zpow_one,zpow_natCast,zpow_zero,one_mul,mul_one,
      Code.slot,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_left h₁,Form.val,Code.jump_val]
    rw [mul_comm A] at hh
    exact hh
  by_cases h₂ : i < 19
  · have he := jet_Y u.d u.s (i-12) (by omega)
    rw [show 12+(i-12) = i by omega] at he
    have hh := h.iter u.state.2.2.2.2.2 h.mt h.nt h.ma h.na h.P h.Y (i-12)
    rw [h.a,h.b] at hh
    rw [he,← Tilt.taylor_iter,show degree i = ((0,((i-12:ℕ):ℤ),1) : Degree) by
      unfold degree; split_ifs <;> first | rfl | omega,
      Frame.unit,zpow_zero,zpow_natCast,zpow_one,one_mul,Code.slot,
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right h₁,ite_eq_left h₂,Form.val,Code.jump_val]
    rw [mul_comm T] at hh
    exact hh
  rw [show degree i = 0 by unfold degree; split_ifs <;> first | rfl | omega,
    Frame.unit_zero,div_one,Code.slot,ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right h₁,ite_eq_right h₂,Form.val,Values.env,
    ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hi]
  exact hz _ (by omega) hi

theorem checked {t : Bool} {p q : ℤ} {l : CPoly} {f : Form}
    (ht : t = true → T = u.k) (hc : (Code.test t p q).check l f = true)
    (he : eval (jetVars u.d u.s) l = 0) :
    ∃ Z : ℕ → ℂ, (∀ i, 25 ≤ i → Z i = (PressureRowModel.vars u.d i u.s : ℂ)) ∧
      (∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (Z i)) ∧ f.val (w.env u Z) = 0 := by
  obtain ⟨Z,hz,hh⟩ := h.tails
  have H : (Code.test t p q).Fits v h.frame (jetVars u.d u.s) (w.env u Z) :=
    ⟨ht,v.small_inv h.pole,h.fast,h.K,h.R,h.E,h.slots Z hz⟩
  exact ⟨Z,hh,hz,H.checked hc he⟩

end Chart
end

end QS.ClockCurve.Curve.OrdinaryPole
