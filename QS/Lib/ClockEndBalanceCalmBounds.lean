module

public import QS.Lib.ClockEndBalanceCalmRules
public import QS.Lib.ClockEndBalanceCalmTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Bounds common to all three speeds remaining for bounded spin. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Calm

open ActiveClock Envelope Rates MomentField LaurentSeries IntermediateField TaylorField

noncomputable section

variable {u : Curve} {w : EndPlace u} {t a b l m : ℂ} {d : ℚ}

structure Data (w : EndPlace u) (t : ℂ) : Prop where
  inputs : Remainder.Inputs w low.wt (X u w) (jetVars u.d u.s)
  sign : Signed w 1
  speed : w.index u.k ≤ 1
  spin : AtValue w u.Y t
  sig : u.Signature (1/2-w.index u.k : ℚ) ((w.index u.k)^2-4*w.index u.k/3+1/2 : ℚ)

theorem data (f : Stationary w 1 t a b l m) (ha : a = 0) (hr : w.index u.k ≤ 1) :
    Data w t := by
  have ht := f.fit.spin 0
  change AtValue w (u.Y/1) _ at ht
  rw [div_one] at ht
  refine ⟨⟨f.fit.signed.hk,?_,?_⟩,f.fit.signed,hr,ht,f.signature rfl ha⟩
  · intro i hi
    rw [X,ite_eq_left (by omega),Full.X,ite_eq_left hi]
  intro i hi
  rw [X,ite_eq_left (by omega),Full.X,ite_eq_left hi]
  exact (Point.bounded f.fit rfl i hi).regular

theorem alg : deviation u w ∈ u.E := sub_mem u.state.2.2.2.2.1 (C_mem _ _)

theorem derivative_eq : derivative ℂ (deviation u w) = derivative ℂ u.p := by
  rw [deviation,map_sub,derivative_C,sub_zero]

theorem jets (hp : OrdGe w.o (deviation u w) d) {i : ℕ} (hi : 6 ≤ i) (hj : i < 12) :
    OrdGe w.o (X u w i) d := by
  have ht := w.D_ge alg hp
  rw [derivative_eq,p,← taylor_deriv] at ht
  have hh := u.E_closed _ u.state.2.2.2.2.1
  rw [p,← taylor_deriv] at hh
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [raw u w (by omega) (by unfold Level.wt; split_ifs <;> omega),
    show 6+j = 5+(j+1) by omega,jet_p _ _ _ (by omega),Function.iterate_succ_apply]
  exact w.jet_ge hh ht j

namespace Data

variable (h : Data w t)
include h

theorem small : w.small (deviation u w) := h.sign.hp

theorem tilt : OrdGe w.o (u.x+c (Complex.I*u.n)) (-2*w.o u.k) := by
  have hc := w.correction_bound h.sign.hk h.sign.growing (y := 1) one_ne_zero
    (one_mem u.E) w.law.one.le (by rw [div_one]; exact h.spin.regular)
    (by rw [show w.index 1 = 0 by rw [EndPlace.index,w.law.one,zero_div]]; linarith [h.speed])
  rw [tiltCorrection,div_one] at hc
  have he := w.law.ge_div (w.mem.mp hc) u.nK
  rw [mul_div_cancel_right₀ _ u.nK,K,w.law.pow u.nk,Nat.cast_ofNat,zero_sub,← neg_mul] at he
  exact he

theorem common (hd : d ≤ -w.o u.k) (i : ℕ) (hi : i < 45) :
    OrdGe w.o (X u w i) (cost i*d) := by
  by_cases hx : 40 ≤ i ∧ i < 43
  · rw [cost,ite_eq_left hx,Int.cast_ofNat]
    have hv : 2*d ≤ -2*w.o u.k := by linarith
    have hw (j : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j j) :
        OrdGe w.o (Full.wave u j) (2*d) := by
      apply (w.law.ge_div (w.mem.mp (w.return_mode hj hm)) u.nK).mono
      rw [K,w.law.pow u.nk,Nat.cast_ofNat]
      linarith
    rcases (show i = 40 ∨ i = 41 ∨ i = 42 by omega) with rfl|rfl|rfl
    · exact h.tilt.mono hv
    · exact hw 1 (by decide) (by unfold TransportPairs.slot; decide)
    exact hw 2 (by decide) (by unfold TransportPairs.slot; decide)
  rw [cost,ite_eq_right hx,Int.cast_zero,zero_mul]
  by_cases hj : i < 39
  · exact h.inputs.reg i hj
  rcases (show i = 39 ∨ i = 43 ∨ i = 44 by omega) with rfl|rfl|rfl
  · exact w.const Complex.I
  · exact w.const (w.index u.k:ℂ)
  exact h.small.ge

theorem q_bound : OrdGe w.o (q.val (X u w)) (-2*w.o u.k) := by
  rw [neg_mul,← mul_neg]
  exact h.inputs.checked (neg_nonneg.mpr h.sign.hk.le) le_rfl (h.common le_rfl)
    (rules_ok u w h.sig) leadingQ u.four_rows.1.q

theorem second_gone (hl : w.index u.k < 1) : ¬u.present 2 2 := by
  have hh := h.inputs.reg 21 (by decide)
  rw [first u w (by decide) rfl] at hh
  exact w.forbidden h.sign.hk (d := 2) (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hh (by simpa using hl)

end Data

end

end QS.ClockCurve.Curve.Calm
