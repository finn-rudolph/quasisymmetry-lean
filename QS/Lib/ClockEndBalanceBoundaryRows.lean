module

public import QS.Lib.ClockEndBalanceBoundaryInput
public import QS.Lib.ClockEndBalanceBoundaryRoot
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Read the boundary equations in ℂ and apply the elementary elimination. -/

public section

namespace QS.ClockCurve.Curve.Cap.Boundary.Args

open ActiveClock Slice.Lift

variable (v : Args) {w : EndPlace v.u}

theorem r_val : R.val v.env = v.r := rfl
theorem s_val : S.val v.env = v.s := rfl
theorem a_val : A.val v.env = v.a := rfl
theorem b_val : B.val v.env = v.b := rfl

theorem q_val : q.val v.env = F v.r v.s v.a := by
  simp only [q,Z,neg,Form.sq,Form.sum,Form.prod,Form.val,v.r_val,v.s_val,v.a_val,F]
  push_cast
  ring

theorem col_val : col.val v.env = G v.r v.s v.a v.b := by
  simp only [col,Z,Form.sq,Form.cube,Form.sum,Form.prod,Form.val,raised_val,
    v.r_val,v.s_val,v.a_val,v.b_val,G]
  push_cast
  ring

theorem m_val : m.val v.env = H v.r v.s v.a v.b := by
  simp only [m,lin,base,Z,Form.sq,Form.cube,Form.sum,Form.prod,Form.val,raised_val,
    v.r_val,v.s_val,v.a_val,v.b_val,H]
  push_cast
  ring

open Packed in
theorem elem (j : Rule) (hj : j ∈ elementary) : j.Holds v.env := by
  have he : j = rn ∨ j = rj := by simpa [elementary] using hj
  rcases he with rfl | rfl
  · change Gives v.env (const 1) (((1:ℤ):ℂ)*(v.u.n*(v.u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ v.u.nn,mul_one]
    exact num v.env 1
  · change Gives v.env (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num v.env (-1)

theorem valid (h : v.Fits w) (j : Packed.Rule) (hj : j ∈ rules) : j.Holds v.env := by
  rcases List.mem_append.mp hj with a | a
  swap
  · exact v.elem _ a
  rcases List.mem_append.mp a with b | b
  swap
  · exact v.elem _ b
  have h₀ : j = rt := by simpa using b
  rw [h₀]
  change Packed.Gives v.env (asPacked Z) (((2:ℤ):ℂ)*(v.t*1))
  convert embed v.env Z using 1
  simp only [Z,Form.sq,Form.val,v.s_val]
  push_cast
  rw [mul_one,h.riccati]
  ring

theorem checked (h : v.Fits w) {p : Cert.CPoly} {d : ℤ} {i j : ℕ} {x f : Form}
    (hb : check src large d p (-128) rules (goal i f) = true)
    (hc : Form.check j p x = true) (he : Cert.eval (jetVars v.u.d v.u.s) p = 0) :
    f.val v.env = 0 := by
  obtain ⟨_,_,h₂₃,h₂₄⟩ := Form.check_sound hc v.env
  have h0 : Cert.eval (masked v.u.d v.u.s) p = 0 := by
    refine (eval_match ?_).trans he
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hi h₂₃
    · exact hi h₂₄
  have hh := (slots h).checked h.hk hb (v.valid h) h0
  simp only [goal,Form.prod,Form.val,raised_val,v.n_val] at hh
  have hn := v.u.nn
  simpa [hn] using hh

theorem end_value (h : v.Fits w) : v.t = 0 := by
  have he := pilot_equations v.u.hr v.u.hs (pilot_of_active v.u.hc v.u.hs v.u.le_four v.u.active)
    v.u.two_le v.u.rows
  have hf := v.checked h Q Form.check_second he.q2
  have hg := v.checked h C Form.check_column he.c32
  have hh := v.checked h M Form.check_third he.q3
  rw [v.q_val] at hf
  rw [v.col_val] at hg
  rw [v.m_val] at hh
  have hr : 0 < v.r := h.hr ▸ w.positive h.hk
  have hs := root hr h.ma h.mb hf hg hh
  have ht := h.riccati
  rw [hs,sub_self] at ht
  exact (mul_eq_zero.mp ht).resolve_left two_ne_zero

end QS.ClockCurve.Curve.Cap.Boundary.Args
