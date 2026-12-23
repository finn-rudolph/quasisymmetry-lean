module

public import QS.Lib.ClockCurveExclusionLeading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Remove all growth steeper than k⁻² and evaluate at equality. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure LaurentSeries ActiveClock MomentField Cert Ray RowLift

variable {u : Curve} (v : EndPlace u) {t : ℚ}

theorem undo_scale {x : Ser} (m : ℕ) (hx : OrdGe v.o (u.k^m*x) t) :
    OrdGe v.o x (t-m*v.o u.k) := by
  have he := v.law.ge_div hx (pow_ne_zero m u.nk)
  rwa [mul_div_cancel_left₀ _ (pow_ne_zero m u.nk),v.law.pow u.nk] at he

theorem apply_scale {x : Ser} (m : ℕ) (hx : Higher v.o x (t-m*v.o u.k)) :
    Higher v.o (u.k^m*x) t := by
  have hh := hx.mul_ge v.law (OrdGe.of_eq (v.law.pow u.nk m))
  rwa [sub_add_cancel,mul_comm] at hh

theorem scale_form {x : Ser} (m r : ℕ) (hx : Higher v.o x (t-m*v.o u.k)) :
    Higher v.o (2*c u.n^r*u.k^m*x) t := by
  have hh := (v.apply_scale m hx).mul_ge v.law
    (v.toPlace.mem.mp (v.reg.mul_mem (ofNat_mem _ 2) (v.reg.pow_mem (v.const u.n) r)))
  rwa [add_zero,mul_comm _ (2*c u.n^r),← mul_assoc] at hh

-- Combine the three computed initial forms and clear their different Laurent scales.
set_option maxHeartbeats 600000 in
theorem impact_at (hk : 0 < v.o u.k) (ht : t ≤ 0) {s : Bool} (hs : s = true ↔ t < 0)
    (hx : OrdGe v.o (u.k^2*u.x) t)
    (ha : OrdGe v.o (u.k^6*u.cosMode 1 1) (5*t))
    (hd : OrdGe v.o (u.k^12*u.sinMode 2 2) (9*t)) :
    Higher v.o ((u.k^2*u.x)^2 + (if s then 0 else c u.n)^2) (2*t) ∧
      Higher v.o (u.k^6*u.cosMode 1 1) (5*t) ∧
      Higher v.o (u.k^12*u.sinMode 2 2) (9*t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hx' := v.undo_scale 2 hx
  have ha' := v.undo_scale 6 ha
  have hd' := v.undo_scale 12 hd
  rw [Nat.cast_ofNat] at hx' ha' hd'
  have hm := v.weak_bounds hk ht hx' ha' hd'
  have he := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  have hd₀ := v.improve_second hk ht hs hx' hm he.c32
  have hi := v.rays_initial hk ht hs hx' hd₀ hm
  have hq := v.row_higher hk ht hs hi Form.check_second
    (Bool.and_eq_true_iff.mp qEdge_ok).1 he.q2
  have hr := v.row_higher hk ht hs hi Form.check_third
    (Bool.and_eq_true_iff.mp mEdge_ok).1 he.q3
  rw [Nat.cast_ofNat,Int.cast_ofNat] at hq hr
  have hQ := v.scale_form (x := eval (replaceY u s) (top s 6 8 jet_Q2_0)) 8 2 (t := 6*t) (by rw [Nat.cast_ofNat]; exact hq)
  have hR := v.scale_form (x := eval (replaceY u s) (top s 10 14 jet_Q3_0)) 14 4 (t := 10*t) (by rw [Nat.cast_ofNat]; exact hr)
  have h₁ : replaceY u s 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
  have h₂ : replaceY u s 2 = c u.n := taylor_const _ _
  have h₃ : replaceY u s 3 = (c u.n)⁻¹ := jet_n_inv u.d u.s
  obtain ⟨h₄,h₅⟩ := faces_val (x := u.x) (a := u.cosMode 1 1) s
    u.nk u.cn rfl h₁ h₂ h₃ rfl rfl rfl rfl rfl
  rw [h₄] at hQ
  rw [h₅] at hR
  have hN : OrdGe v.o (if s then 0 else c u.n) t := by
    split
    · exact OrdGe.zero _
    · exact (OrdGe.of_eq v.ord_n).mono ht
  obtain ⟨hA,hB⟩ := impact v.law (OrdGe.of_eq v.ord_two) hx ha hN
    (mul_ne_zero two_ne (pow_ne_zero 2 u.cn))
    (by rw [v.law.mul _ _ two_ne (pow_ne_zero _ u.cn), v.ord_two, v.law.pow u.cn,
      v.ord_n,mul_zero,zero_add]) hQ
    (Higher.cancel v.law (by norm_num : (3 : Ser) ≠ 0)
      (by simpa only [map_ofNat] using v.trivial 3 (by norm_num)) hR)
  exact ⟨hA,hB,v.apply_scale 12 (by rw [Nat.cast_ofNat]; exact hd₀)⟩

theorem large_limit (hk : 0 < v.o u.k) :
    v.small ((u.K*u.x)^2+c u.n^2) ∧ v.small (u.k^6*u.cosMode 1 1) := by
  have h (t : ℚ) (ht : t < 0) (hx : OrdGe v.o (u.k^2*u.x) t)
      (ha : OrdGe v.o (u.k^6*u.cosMode 1 1) (5*t))
      (hd : OrdGe v.o (u.k^12*u.sinMode 2 2) (9*t)) :
      Higher v.o (u.k^2*u.x) t ∧ Higher v.o (u.k^6*u.cosMode 1 1) (5*t) ∧
        Higher v.o (u.k^12*u.sinMode 2 2) (9*t) := by
    obtain ⟨h₁,h₂⟩ := v.impact_at hk ht.le (s := true) (by simp [ht]) hx ha hd
    simp only [↓reduceIte, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h₁
    exact ⟨Higher.root v.law (by decide : 0 < 2) (by rw [Nat.cast_ofNat]; exact h₁),h₂⟩
  obtain ⟨hx,ha,hd⟩ := no_poles h
  have hi := v.impact_at hk le_rfl (s := false) (by simp) hx (by simpa using ha) (by simpa using hd)
  simpa only [mul_zero,Bool.false_eq_true,↓reduceIte,K,Place.small] using
    And.intro hi.1 hi.2.1

end QS.ClockCurve.Curve.EndPlace
