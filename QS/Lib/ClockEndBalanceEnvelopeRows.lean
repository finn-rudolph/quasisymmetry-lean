module

public import QS.Lib.ClockEndBalanceEnvelope
public import QS.Lib.ClockEndBalanceValues
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Apply the two endpoint estimates to the three inhomogeneous rows. -/

public section

namespace QS.ClockCurve.Curve.Envelope

open ActiveClock Cert RowLift MomentField IntermediateField LaurentSeries

variable {u : Curve} {v : EndPlace u} {b : Blend}

structure Basic (v : EndPlace u) (b : Blend) : Prop where
  k : v.o u.k = b.t+b.z
  x : u.x ∈ v.reg
  p : u.p ∈ v.reg
  y : OrdGe v.o u.Y (b.cost Level.y)

namespace Basic

variable (h : Basic v b)
include h

theorem slots {m : ℕ} (hm : m ≤ 23)
    (ha : 19 < m → OrdGe v.o (u.cosMode 1 1) (b.cost Level.a))
    (hc : 21 < m → OrdGe v.o (u.cosMode 2 2) (b.cost Level.b))
    (i : ℕ) (_ : i < 39) (hi : i < m ∨ 25 ≤ i) :
    OrdGe v.o (jetVars u.d u.s i) (b.cost fun f => f.wt i) := by
  by_cases hl : i < 4 ∨ 25 ≤ i
  · rcases (show i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3 ∨ 25 ≤ i) by omega) with rfl|rfl|h'
    · simp only [Blend.cost,Level.wt,ite_true,Int.cast_one,one_mul]
      exact OrdGe.of_eq h.k
    · rw [show jetVars u.d u.s 1 = u.k⁻¹ from jet_k_inv u.hr u.hs]
      exact OrdGe.of_eq (by rw [v.law.inv u.nk,h.k]; norm_num [Blend.cost,Level.wt]; ring)
    obtain ⟨a, he⟩ := IntermediateField.mem_bot.mp (jet_const ⊥ u.d u.s _ h')
    rw [← he,algebraMap_C]
    have hw (f : Level) : f.wt i = 0 := by unfold Level.wt; split_ifs <;> omega
    simp only [Blend.cost,hw,Int.cast_zero,zero_mul,zero_add]
    exact v.const _
  by_cases h₅ : i < 12
  · have hw (f : Level) : f.wt i = 0 := by unfold Level.wt; split_ifs <;> omega
    simp only [Blend.cost,hw,Int.cast_zero,zero_mul,zero_add]
    by_cases he : i = 4
    · subst i; exact h.x
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jet_p u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.1 h.p l
  by_cases h₆ : i < 19
  · have hw (f : Level) : f.wt i = f.y := by unfold Level.wt; split_ifs <;> first | rfl | omega
    simp only [Blend.cost,hw]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [jet_Y u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.2 h.y l
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl|rfl|rfl|rfl
  · exact ha (by omega)
  · exact (v.phase_bounds (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).mp (ha (by omega))
  · exact hc (by omega)
  · exact (v.phase_bounds (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).mp (hc (by omega))

theorem oscillator {m : ℕ} {d : Level → ℤ} (hm : m ≤ 23)
    (ha : 19 < m → OrdGe v.o (u.cosMode 1 1) (b.cost Level.a))
    (hc : 21 < m → OrdGe v.o (u.cosMode 2 2) (b.cost Level.b))
    (p : CPoly) (f : Form) (hf : f.ok = true)
    (he : eval (jetVars u.d u.s) p = 0)
    (ht : stable m d (addP p (negP f.code)) = true) :
    OrdGe v.o (f.val (jetVars u.d u.s)) (b.cost d) := by
  have hb := b.eval_bound (jetVars u.d u.s) (h.slots hm ha hc) ht
  rw [eval_addP,he,zero_add,eval_negP,Form.eval_code _ f hf] at hb
  simpa only [neg_neg] using v.law.ge_neg hb

theorem first : OrdGe v.o (2*u.p*u.cosMode 1 1+2*c u.n*u.sinMode 1 1) (b.cost Level.a) := by
  have ht := h.oscillator (d := Level.a) (by decide : 19 ≤ 23)
    (by omega) (by omega) jet_Q2_0 oscA (by decide +kernel) u.four_rows.1.q testA
  change OrdGe v.o (((2:ℤ):Ser)*(u.p*u.cosMode 1 1) +
    ((2:ℤ):Ser)*(jetVars u.d u.s 2*u.sinMode 1 1)) _ at ht
  rw [Int.cast_ofNat,jet_n,← mul_assoc,← mul_assoc] at ht
  exact ht

theorem second (ha : OrdGe v.o (u.cosMode 1 1) (b.cost Level.a)) :
    OrdGe v.o (u.cosMode 2 2) (b.cost Level.b) := by
  have ht := h.oscillator (d := Level.b) (by decide : 21 ≤ 23)
    (fun _ => ha) (by omega) jet_C_0 oscB (by decide +kernel) u.four_rows.1.c testB
  change OrdGe v.o (((-12:ℤ):Ser)*u.sinMode 2 2) _ at ht
  rw [← map_intCast c] at ht
  have hn : c ((-12:ℤ):ℂ) ≠ 0 := (map_ne_zero c).mpr (by norm_num)
  exact (v.phase_bounds (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).mpr
      (v.cancel hn (v.ord_c hn) ht)

theorem third (testD : stable 23 Level.d tailD = true) (ha : OrdGe v.o (u.cosMode 1 1) (b.cost Level.a))
    (hc : OrdGe v.o (u.cosMode 2 2) (b.cost Level.b)) :
    OrdGe v.o (c (-72)*u.cosMode 3 1+c 216*u.cosMode 3 3) (b.cost Level.d) := by
  have ht := h.oscillator (d := Level.d) (by decide : 23 ≤ 23)
    (fun _ => ha) (fun _ => hc) jet_N_0 oscD (by decide +kernel) u.four_rows.2 testD
  change OrdGe v.o (((-72:ℤ):Ser)*u.cosMode 3 1+((216:ℤ):Ser)*u.cosMode 3 3) _ at ht
  simpa only [Int.cast_neg,Int.cast_ofNat,map_neg,map_ofNat] using ht

end Basic

end QS.ClockCurve.Curve.Envelope
