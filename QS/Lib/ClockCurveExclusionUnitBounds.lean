module

public import QS.Lib.ClockCurveExclusionDomain
public import QS.Lib.ActiveClockFieldBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Unit-curvature chart. Adapt the weight estimates of ActiveClockFieldLeading and Bounds to a
place that is trivial on ℂ but can be nontrivial on the curvature field. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure LaurentSeries ActiveClock MomentField Cert IntermediateField

variable {u : Curve} (v : EndPlace u) {t : ℚ}

theorem ord_two : v.o 2 = 0 := by
  simpa only [map_ofNat] using v.trivial 2 two_ne_zero

theorem ord_n : v.o (c u.n) = 0 := v.trivial _ u.nn

theorem P_mem : u.P ∈ v.reg := by
  have h := v.law.ge_div (v.D_ge u.state.1 (OrdGe.of_eq rfl)) u.nk
  simpa only [sub_self] using! h

theorem initial_p (ht : t < 0) (hx : OrdGe v.o u.x t) : Initial v.o u.p u.x t := by
  have h := Higher.of_ge (v.toPlace.mem.mp v.P_mem) ht
  rw [u.pn]
  exact ⟨v.law.ge_add h.ge hx, by rwa [add_sub_cancel_right]⟩

theorem initial_Y (hv : v.o u.k = 0) (ht : t < 0) (hx : OrdGe v.o u.x t) :
    Initial v.o u.Y (-(u.k ^ 2 * u.x ^ 2) / (2 * c u.n)) (2 * t) := by
  have hk : v.o u.K = 0 := by rw [K, v.law.pow u.nk, hv, mul_zero]
  have hn := mul_ne_zero two_ne u.cn
  have ha := div_ne_zero hn u.nK
  have ho : v.o (2 * c u.n / u.K) = 0 := by
    rw [v.law.div hn u.nK, v.law.mul _ _ two_ne u.cn, v.ord_two, v.ord_n, hk]
    norm_num
  have he : c u.n ^ 2 * (1 - u.K⁻¹ ^ 2) ∈ v.reg :=
    v.reg.mul_mem (v.reg.pow_mem (v.const _) _)
      (v.reg.sub_mem v.reg.one_mem (v.reg.pow_mem (v.inv_mem hk.le) _))
  have hb := Higher.of_ge (v.toPlace.mem.mp he) (by linarith : 2*t < 0)
  have hd := Higher.of_ge (v.D_ge u.state.2.2.2.1 hx) (by linarith : 2*t < t)
  have h₀ := hd.sub v.law hb
  rw [u.Dx, show ∀ a b d : Ser, a + b + d - b = a + d by intros; ring] at h₀
  have h₁ : Higher v.o (u.Y - -(u.k ^ 2 * u.x ^ 2) / (2 * c u.n)) (2 * t) := by
    apply Higher.cancel v.law ha ho
    convert h₀ using 1
    change 2 * c u.n / u.K * (u.Y - -(u.K * u.x ^ 2) / (2 * c u.n)) = _
    rw [mul_sub, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_cancel₀ _ hn]
    have hne := u.nK
    field_simp
    ring
  refine ⟨v.cancel ha ho ?_, h₁⟩
  have h₂ : OrdGe v.o (u.x ^ 2) (2*t) := by simpa using v.law.ge_pow hx 2
  convert v.law.ge_sub h₀.ge h₂ using 1
  ring

theorem form_higher {w : ℕ → Ser} (ht : t < 0)
    (h : ∀ i, Initial v.o (masked u.d u.s i) (w i) (wt i * t))
    {q : CPoly} {n : ℕ} {f : Form} (hc : Form.check n q f = true)
    (he : eval (jetVars u.d u.s) q = 0) : Higher v.o (f.val w) (n * t) := by
  obtain ⟨hb, hf, h₂₃, h₂₄⟩ := Form.check_sound hc w
  have h0 : eval (masked u.d u.s) q = 0 := by
    refine (eval_match ?_).trans he
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hi h₂₃
    · exact hi h₂₄
  rw [← hf]
  exact (initial_eval v.law (fun a => v.toPlace.mem.mp (intCast_mem v.reg a)) ht h hb).finish
    v.law h0

theorem pilot_bounds (hv : v.o u.k = 0) (ht : t < 0) (hx : OrdGe v.o u.x t)
    (ha : OrdGe v.o (jetVars u.d u.s 19) (5 * t)) (hb : OrdGe v.o (jetVars u.d u.s 22) (9 * t)) :
    ∀ i, OrdGe v.o (masked u.d u.s i) (wt i * t) := by
  have hp := (v.initial_p ht hx).bound
  have hy := (v.initial_Y hv ht hx).bound
  intro i
  unfold masked
  split
  · exact OrdGe.zero _
  rename_i hi
  by_cases hl : i < 4 ∨ 25 ≤ i
  · rw [show wt i = 0 by unfold wt; split_ifs <;> omega, Nat.cast_zero, zero_mul]
    rcases (show i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3 ∨ 25 ≤ i) by omega) with rfl | rfl | h
    · exact OrdGe.of_eq hv
    · rw [jet_k_inv u.hr u.hs]
      exact v.inv_mem hv.le
    · obtain ⟨a, he⟩ := IntermediateField.mem_bot.mp (jet_const ⊥ u.d u.s _ h)
      rw [← he, algebraMap_C]
      exact v.const _
  by_cases h₄ : i = 4
  · subst i
    rw [show wt 4 = 1 from rfl, Nat.cast_one, one_mul]
    exact hx
  by_cases h₅ : i < 12
  · rw [show wt i = 1 by unfold wt; split_ifs <;> omega, Nat.cast_one, one_mul]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ i by omega)
    rw [jet_p u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.1 hp l
  by_cases h₆ : i < 19
  · rw [show wt i = 2 by unfold wt; split_ifs <;> omega, Nat.cast_ofNat]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (show 12 ≤ i by omega)
    rw [jet_Y u.d u.s l (by omega)]
    exact v.jet_ge u.state.2.2.2.2.2 hy l
  rcases (show i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 by omega) with rfl | rfl | rfl | rfl
  · rw [show wt 19 = 5 from rfl, Nat.cast_ofNat]
    exact ha
  · rw [show wt 20 = 5 from rfl, Nat.cast_ofNat]
    exact (v.phase_bounds (by decide : 1 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)).mp ha
  · rw [show wt 21 = 9 from rfl, Nat.cast_ofNat]
    exact (v.phase_bounds (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)).mpr hb
  · rw [show wt 22 = 9 from rfl, Nat.cast_ofNat]
    exact hb

theorem face_initial (hv : v.o u.k = 0) (ht : t < 0) (hx : OrdGe v.o u.x t)
    (hb : Higher v.o (jetVars u.d u.s 22) (9 * t))
    (hm : ∀ i, OrdGe v.o (masked u.d u.s i) (wt i * t)) :
    ∀ i, Initial v.o (masked u.d u.s i) (face u.d u.s i) (wt i * t) := by
  intro i
  unfold face
  split_ifs with h₅ h₁₂ h₂₁
  · subst i
    rw [show wt 5 = 1 from rfl, Nat.cast_one, one_mul]
    exact v.initial_p ht hx
  · subst i
    rw [show wt 12 = 2 from rfl, Nat.cast_ofNat]
    exact v.initial_Y hv ht hx
  · subst i
    rw [show wt 21 = 9 from rfl, Nat.cast_ofNat]
    exact .zero (v.phase_strict (by decide : 2 ≤ 4)
      (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2) hb)
  · exact .refl (hm i)

end QS.ClockCurve.Curve.EndPlace
