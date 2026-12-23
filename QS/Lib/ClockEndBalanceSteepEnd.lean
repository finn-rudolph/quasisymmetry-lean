module

public import QS.Lib.ClockEndBalanceSteep
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Simultaneous bounds for the tilt, spin and the first two modes
at every logarithmic curvature pole. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open ActiveClock LaurentSeries MomentField Cert RowLift IntermediateField Cap

variable {u : Curve} (v : EndPlace u) {t : ℚ}

theorem large_bounds (hx : OrdGe v.o u.x t) (hp : OrdGe v.o u.p t)
    (hy : OrdGe v.o (u.Y/u.K) (2*t))
    (ha : OrdGe v.o (inputs u 19) (5*t)) (hb : OrdGe v.o (inputs u 22) (9*t)) :
    ∀ i, OrdGe v.o (inputs u i) (wt i * t) := by
  intro i
  by_cases hl : i < 4 ∨ 25 ≤ i
  · rw [show wt i = 0 by unfold wt; split_ifs <;> omega,Nat.cast_zero,zero_mul]
    rcases (show i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3 ∨ 25 ≤ i) by omega) with rfl | rfl | h
    · rw [Cap.k]; exact OrdGe.of_eq v.law.one
    · rw [Cap.ki]; exact OrdGe.of_eq v.law.one
    · obtain ⟨a, he⟩ := IntermediateField.mem_bot.mp (jet_const ⊥ u.d u.s _ h)
      rw [Cap.none (by omega),← he,algebraMap_C]
      exact v.const _
  by_cases h₄ : i = 4
  · subst i
    rw [Cap.none (by decide),show wt 4 = 1 from rfl,Nat.cast_one,one_mul]
    exact hx
  by_cases h₅ : i < 12
  · rw [Cap.none (by omega),show wt i = 1 by unfold wt; split_ifs <;> omega,Nat.cast_one,one_mul]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jet_p u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.1 hp l
  by_cases h₆ : i < 19
  · rw [show wt i = 2 by unfold wt; split_ifs <;> omega,Nat.cast_ofNat]
    unfold inputs scaled masked
    rw [ite_eq_right (by omega),show large i = (2:ℕ) by unfold large; split_ifs <;> first | rfl | omega,
      scaled_nat,v.norm_ge]
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [jet_Y u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.2 ((v.norm_ge 2).mp hy) l
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show wt 19 = 5 from rfl,Nat.cast_ofNat]; exact ha
  · rw [show wt 20 = 5 from rfl,Nat.cast_ofNat,Cap.b]
    rw [Cap.a] at ha
    exact (v.normalized_phase (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1) 4).mp ha
  · rw [show wt 21 = 9 from rfl,Nat.cast_ofNat,c₂]
    rw [d₂] at hb
    exact (v.normalized_phase (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) 6).mpr hb
  · rw [show wt 22 = 9 from rfl,Nat.cast_ofNat]; exact hb
  · simp only [inputs,scaled,masked,ite_true,true_or,Slice.scale,zero_mul]
    exact OrdGe.zero _
  · simp only [inputs,scaled,masked,ite_true,or_true,Slice.scale,zero_mul]
    exact OrdGe.zero _

theorem large_face (hk : v.o u.k < 0) (ht : t < 0) (hx : OrdGe v.o u.x t)
    (hb : Higher v.o (inputs u 22) (9*t))
    (hm : ∀ i, OrdGe v.o (inputs u i) (wt i*t)) :
    ∀ i, Initial v.o (inputs u i) (Cap.face u i) (wt i*t) := by
  intro i
  unfold Cap.face
  split_ifs with h₅ h₁₂ h₂₁
  · subst i
    rw [show wt 5 = 1 from rfl,Nat.cast_one,one_mul,Cap.none (by decide)]
    exact v.initial_p ht hx
  · subst i
    rw [show wt 12 = 2 from rfl,Nat.cast_ofNat,show inputs u 12 = u.Y/u.K from scaled_nat u 2 _]
    exact v.normalized_Y hk ht hx
  · subst i
    rw [show wt 21 = 9 from rfl,Nat.cast_ofNat,c₂]
    rw [d₂,v.norm_gt] at hb
    exact .zero ((v.norm_gt 6).mpr (v.phase_strict (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hb))
  · exact .refl (hm i)

theorem large_strict (hk : v.o u.k < 0) (ht : t < 0) (hx : OrdGe v.o u.x t)
    (ha : OrdGe v.o (inputs u 19) (5*t)) (hb : OrdGe v.o (inputs u 22) (9*t)) :
    Higher v.o u.x t ∧ Higher v.o (inputs u 19) (5*t) ∧ Higher v.o (inputs u 22) (9*t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have hm := v.large_bounds hx (v.initial_p ht hx).bound (v.normalized_Y hk ht hx).bound ha hb
  have h₁ : Higher v.o (inputs u 22) (9*t) := by
    have hC := Cap.top hk ht (fun i => Initial.refl (hm i)) Cap.c₃ Form.check_column he.c32
    rw [Form.column_val,Nat.cast_ofNat] at hC
    exact Higher.cancel v.law (by norm_num : (-12:Ser) ≠ 0)
      (by simpa only [map_neg,map_ofNat] using v.trivial (-12) (by norm_num)) hC
  have hf := v.large_face hk ht hx h₁ hm
  have h₂ := Cap.top hk ht hf Cap.q Form.check_second he.q2
  have h₃ := Cap.top hk ht hf Cap.m Form.check_third he.q3
  have hk₀ : Cap.face u 0 = 1 := Cap.k u
  have hk₁ : Cap.face u 1 = (1:Ser)⁻¹ := by rw [inv_one]; exact Cap.ki u
  have hn : Cap.face u 2 = c u.n := (Cap.none (u := u) (i := 2) (by decide)).trans (taylor_const _ _)
  have hn' : Cap.face u 3 = (c u.n)⁻¹ :=
    (Cap.none (u := u) (i := 3) (by decide)).trans (jet_n_inv _ _)
  have hx' : Cap.face u 4 = u.x := Cap.none (u := u) (i := 4) (by decide)
  have hy : Cap.face u 12 = -((1:Ser)^2*u.x^2)/(2*c u.n) := by rw [one_pow,one_mul]; rfl
  rw [Form.second_val (a := inputs u 19) one_ne_zero u.cn hk₁ hn hx' rfl hy rfl,Nat.cast_ofNat] at h₂
  rw [Form.third_val (a := inputs u 19) one_ne_zero u.cn hk₀ hk₁ hn hn' hx' rfl hy rfl rfl,
    Nat.cast_ofNat] at h₃
  have hn₁ : (1:Ser)^4/c u.n^2 ≠ 0 := div_ne_zero (by norm_num) (pow_ne_zero _ u.cn)
  have hn₂ : v.o ((1:Ser)^4/c u.n^2) = 0 := by
    rw [v.law.div (by norm_num) (pow_ne_zero _ u.cn),one_pow,v.law.one,v.law.pow u.cn,
      v.ord_n,mul_zero,sub_zero]
  have h₄ : v.o (3/(2*(1:Ser)^2)) = 0 := by
    rw [one_pow,mul_one,v.law.div (by norm_num) two_ne,v.ord_two,sub_zero]
    simpa only [map_ofNat] using v.trivial 3 (by norm_num)
  obtain ⟨h₅,h₆⟩ := dominant_strict v.law two_ne v.ord_two hn₁ hn₂ hx h₂
    (Higher.cancel v.law (by norm_num) h₄ h₃)
  exact ⟨h₅,h₆,h₁⟩

theorem large_regular (hk : v.o u.k < 0) :
    u.x ∈ v.reg ∧ u.Y/u.K ∈ v.reg ∧
      u.cosMode 1 1/u.k^4 ∈ v.reg ∧ u.sinMode 2 2/u.k^6 ∈ v.reg := by
  obtain ⟨hx,ha,hb⟩ := no_poles (fun _ => v.large_strict hk)
  rw [Cap.a] at ha
  rw [d₂] at hb
  refine ⟨hx,?_,ha,hb⟩
  have h := v.reg.sub_mem
    (v.reg.sub_mem (v.D_ge u.state.2.2.2.1 hx) (v.reg.pow_mem hx 2))
    (v.reg.mul_mem (v.reg.pow_mem (v.const u.n) 2)
      (v.reg.sub_mem v.reg.one_mem (v.reg.pow_mem (v.inv_K hk).regular 2)))
  have hn := mul_ne_zero two_ne u.cn
  apply v.cancel hn (by rw [v.law.mul _ _ two_ne u.cn,v.ord_two,v.ord_n,zero_add])
  convert v.mem.mp h using 1
  rw [u.Dx]
  ring

end QS.ClockCurve.Curve.EndPlace
