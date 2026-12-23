module

public import QS.Lib.ClockEndBalanceMiddleSingular
public import QS.Lib.ClockEndBalanceMiddleRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Exclude every order strictly between the pole orders of k and K. -/

public section

namespace QS.ClockCurve.Curve.Middle

open ActiveClock Envelope Cert RowLift Cap.Boundary Slice.Lift

variable {u : Curve} {w : EndPlace u} {s : ℚ} {a b : ℂ}

theorem q_value (v : Args) : q.val v.env = F v.r v.s v.t v.a := by
  have ht : Middle.P.val v.env = v.t := rfl
  simp only [q,neg,Form.sum,Form.prod,Form.val,Form.sq,ht,v.r_val,v.s_val,v.a_val,F]
  push_cast
  ring

theorem col_value (v : Args) : col.val v.env = G v.r v.s v.t v.a v.b := by
  have ht : Middle.P.val v.env = v.t := rfl
  simp only [col,neg,Form.sum,Form.prod,Form.val,Form.sq,ht,v.r_val,v.s_val,v.a_val,v.b_val,G]
  push_cast
  ring

theorem m_value (v : Args) : m.val v.env = H v.r v.s v.t v.a v.b := by
  have ht : Middle.P.val v.env = v.t := rfl
  simp only [m,neg,Form.sum,Form.prod,Form.val,Form.sq,ht,v.r_val,v.s_val,v.a_val,v.b_val,H]
  push_cast
  ring

namespace Band

variable (h : Band w s) (f : Fits w s a b)
include h f

theorem equation {d e r : ℤ} {p : CPoly} {g : Form} (hr : r ≠ 0)
    (hc : Cone.check src weights d e p 1 elementary (residual r g) = true)
    (hm : absence 23 p = true)
    (he : w.small (Cone.norm h.scales d e (eval (jetVars u.d u.s) p))) :
    g.val (input w s a b).env = 0 := by
  let v := input w s a b
  have hm' : eval (masked u.d u.s) p = eval (jetVars u.d u.s) p := by
    apply eval_match
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl|rfl)
    · exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hm 0 (by decide)))
    · exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp hm 1 (by decide)))
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hh := ((Packed.num v.env 1).mul (embed v.env (Cone.top src weights d e p))).rewriteAll v.elem
  have h₀ := hh.checked (embed v.env (residual r g)) hc
  have h₁ := (h.slots f).row hb
  rw [hm'] at h₁
  have hz : AtValue w (Cone.norm h.scales d e (eval (jetVars u.d u.s) p)) 0 := by
    rwa [AtValue,map_zero,sub_zero]
  have hs := h₁.unique hz
  have hn : v.env 2 ≠ 0 := u.nn
  have hz : (r:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
  change (Cone.top src weights d e p).val v.env = 0 at hs
  rw [hs,mul_zero,eq_comm] at h₀
  simp only [residual,Form.sq,Form.prod,Form.val,
    mul_eq_zero,hz,hn,false_or] at h₀
  exact h₀

theorem exceptional : s = 1 ∧ w.index u.Y = 1/2 ∧ a = 2 ∧ b = 0 := by
  have hf := h.equation f (by decide : (-2:ℤ) ≠ 0) Q (by decide +kernel)
    (by rw [u.four_rows.1.q,Cone.norm,zero_mul,zero_mul]; exact Or.inl rfl)
  have hg := h.equation f (by decide : (6:ℤ) ≠ 0) C (by decide +kernel)
    (by rw [u.four_rows.1.c,Cone.norm,zero_mul,zero_mul]; exact Or.inl rfl)
  rw [q_value] at hf
  rw [col_value] at hg
  exact root (w.positive h.hk) h.below h.sign f.ma f.mb hf hg

omit f in
theorem impossible : False := by
  obtain ⟨a,b,f⟩ := h.fits
  obtain ⟨rfl,hp,rfl,rfl⟩ := h.exceptional f
  have hm := h.equation f (by decide : (-6:ℤ) ≠ 0) M (by decide +kernel) (h.tail_small hp)
  rw [m_value] at hm
  change H (w.index u.k) ((1:ℚ):ℂ) (w.index u.Y) 2 0 = 0 at hm
  rw [hp,Rat.cast_one,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hm
  exact final_test (by linarith [h.below] : w.index u.k < 1/2) hm

end Band

end QS.ClockCurve.Curve.Middle

namespace QS.ClockCurve.Curve.EndPlace

variable {u : Curve} (w : EndPlace u)

theorem Y_over_k (hk : w.o u.k < 0) : u.Y/u.k ∈ w.reg := by
  obtain ⟨s,h⟩ := w.sign_exists hk
  by_cases hn : u.Y = 0
  · rw [hn,zero_div]; exact w.reg.zero_mem
  have ht := (w.Y_over_K hk).resolve_left (div_ne_zero hn u.nK)
  rw [w.law.div hn u.nK,K,w.law.pow u.nk,Nat.cast_ofNat] at ht
  refine Or.inr ?_
  rw [w.law.div hn u.nk,sub_nonneg]
  exact le_of_not_gt fun he => (show Middle.Band w s from ⟨h,hn,he,by linarith⟩).impossible

end QS.ClockCurve.Curve.EndPlace
