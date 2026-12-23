module

public import QS.Lib.ClockEndBalanceMiddleInput
import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.ClockCurveExclusionShiftEval
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cancellation of the potentially larger terms of M

On the exceptional branch the second harmonic is absent. The first
harmonic coefficient vanishes after division by the spin. It suffices
to bound the tilt correction, without computing its residue.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Middle

open ActiveClock Envelope LaurentSeries IntermediateField MomentField Cert RowLift

noncomputable section

variable {u : Curve} {w : EndPlace u}

def factor (u : Curve) := c u.n^2 - 2*u.x*u.p - u.x*(derivative ℂ u.Y/u.Y)
  - 4*u.p*((derivative ℂ)^[1] u.Y/u.Y) + 2*((derivative ℂ)^[2] u.Y/u.Y)

def phase (u : Curve) := (u.sinMode 1 1-u.x*u.cosMode 1 1/c u.n)*u.K/u.Y^3

def coefficient (u : Curve) (y : Ser) :=
  c u.n^2*(u.Y/y) - 2*u.x*u.p*(u.Y/y) - u.x*(derivative ℂ u.Y/y)
  - 4*u.p*(derivative ℂ u.Y/y) + 2*((derivative ℂ)^[2] u.Y/y)

theorem singular_exact (ha : ¬u.present 2 2) {y : Ser} (hn : y ≠ 0) :
    singular.val (jetVars u.d u.s)/y =
      coefficient u y*(6*(u.sinMode 1 1-u.x*u.cosMode 1 1/c u.n)) := by
  obtain ⟨he,hf⟩ := inactive_zero u.hr u.hs (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) ha
  have h₃ : jetVars u.d u.s 3 = (c u.n)⁻¹ := jet_n_inv _ _
  have hy (i : ℕ) (hi : i ≤ 6) : jetVars u.d u.s (12+i) = (derivative ℂ)^[i] u.Y :=
    (jet_Y _ _ i hi).trans (Tilt.taylor_iter _ _ _).symm
  simp only [singular,rest,Slice.Lift.neg,Form.prod,Form.sq,Form.sum,Form.val,
    show jetVars u.d u.s 2 = c u.n from jet_n _ _,h₃,
    show jetVars u.d u.s 4 = u.x from rfl,show jetVars u.d u.s 5 = u.p from rfl,
    show jetVars u.d u.s 12 = u.Y from rfl,show jetVars u.d u.s 13 = _ from hy 1 (by decide),
    show jetVars u.d u.s 14 = _ from hy 2 (by decide),show jetVars u.d u.s 19 = u.cosMode 1 1 from rfl,
    show jetVars u.d u.s 20 = u.sinMode 1 1 from rfl,show jetVars u.d u.s 21 = 0 from he,
    show jetVars u.d u.s 22 = 0 from hf,mul_zero,add_zero,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
  unfold coefficient
  rw [Function.iterate_one]
  have hc := u.cn
  field_simp
  ring

theorem tail_exact (u : Curve) :
    eval (jetVars u.d u.s) tail = -singular.val (jetVars u.d u.s) := by
  have ha (x : ℕ → Ser) (p : CPoly) (he : eval x p = 0) :
      eval x (addP p (negP singular.code)) = -singular.val x := by
    rw [eval_addP,he,zero_add,eval_negP,Form.eval_code _ singular (by decide +kernel)]
  exact ha _ _ u.four_rows.1.m

namespace Band

variable (h : Band w 1) (hp : w.index u.Y = 1/2)
include h hp

theorem no_second : ¬u.present 2 2 := by
  intro ha
  obtain ⟨hn,he⟩ := (w.phase_exact (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) ha).1
  have ho := h.modes.2.resolve_left hn
  rw [EndPlace.index,div_eq_iff w.pole.ne] at hp
  rw [he,Nat.cast_ofNat] at ho
  linarith [w.pole]

theorem tilt : u.tiltCorrection u.Y ∈ w.reg := by
  have hx : AtValue w u.x (-Complex.I*u.n) := by
    simpa only [EndPlace.rate,Rat.cast_neg,Rat.cast_one,mul_neg,mul_one,neg_mul] using h.hx
  exact w.correction_bound h.hk hx h.ny u.state.2.2.2.2.2 h.neg.le
    (by rw [div_self h.ny]; exact w.reg.one_mem) (by linarith [h.below])

theorem phase_bound : phase u ∈ w.reg := by
  have hc : u.cosMode 1 1/u.Y^2 ∈ w.reg := by
    by_cases hn : u.cosMode 1 1 = 0
    · rw [hn,zero_div]; exact w.reg.zero_mem
    exact Or.inr (by rw [w.law.div hn (pow_ne_zero _ h.ny),w.law.pow h.ny,Nat.cast_ofNat]
                     exact sub_nonneg.mpr (h.modes.1.resolve_left hn))
  have hk : u.K/u.Y^3 ∈ w.reg := by
    refine Or.inr ?_
    rw [w.law.div u.nK (pow_ne_zero _ h.ny),K,w.law.pow u.nk,w.law.pow h.ny,
      Nat.cast_ofNat,Nat.cast_ofNat]
    linarith [h.lt,h.hk]
  have ha := w.reg.mul_mem (w.return_mode (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)) hk
  have hb := w.reg.mul_mem (w.reg.mul_mem (h.tilt hp) hc) (w.const u.n⁻¹)
  convert w.reg.sub_mem ha hb using 1
  rw [phase,tiltCorrection,map_inv₀,map_mul]
  have hy := h.ny
  have hn := u.cn
  field_simp
  ring

theorem factor_small : w.small (factor u) := by
  have h₂ := AtValue.fixed w 2
  have h₄ := AtValue.fixed w 4
  have h₁ := h.iter 1
  have hh := (((((AtValue.fixed w u.n).pow 2).sub ((h₂.mul h.hx).mul h.hp)).sub
    (h.hx.mul h₁)).sub ((h₄.mul h.hp).mul h₁)).add (h₂.mul (h.iter 2))
  simp only [map_ofNat,hp,EndPlace.rate,Rat.cast_div,Rat.cast_one,Rat.cast_neg,
    Rat.cast_sub,Rat.cast_ofNat] at hh
  have hz : AtValue w (factor u) 0 := by
    unfold factor
    simp only [Function.iterate_one,pow_one] at hh ⊢
    convert hh using 1
    all_goals first | rfl | ring1 | linear_combination (-u.n^2 : ℂ)*Complex.I_sq
  rwa [AtValue,map_zero,sub_zero] at hz

theorem singular_eq : Cone.norm h.scales 6 2 (singular.val (jetVars u.d u.s)) =
    factor u*(6*phase u) := by
  have he := singular_exact (h.no_second hp) h.ny
  have he' : coefficient u u.Y = factor u := by
    simp only [coefficient,factor,div_self h.ny,mul_one,Function.iterate_one]
  rw [he',div_eq_iff h.ny] at he
  rw [h.norm_m,he,phase]
  have hy := h.ny
  field_simp

theorem tail_small : w.small (Cone.norm h.scales 6 2 (eval (jetVars u.d u.s) tail)) := by
  have neg_norm (x : Ser) : Cone.norm h.scales 6 2 (-x) = -Cone.norm h.scales 6 2 x := by
    unfold Cone.norm
    ring
  rw [tail_exact,neg_norm,h.singular_eq hp]
  have hs := (h.factor_small hp).mul (w.reg.mul_mem (ofNat_mem _ 6) (h.phase_bound hp))
  convert hs.mul (w.reg.neg_mem w.reg.one_mem) using 1
  ring

end Band

end

end QS.ClockCurve.Curve.Middle
