module

public import QS.Lib.ClockDivergentWave
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Interpretation of the finite elimination. The equations used to
build the rules are true on the given integer jets. The factor 120 is
the common integer normalization of the final identity. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Divergent

open ActiveClock Packed IntegerJet Eliminate

noncomputable section

variable {u : Curve} {w : EndPlace u} {J : IntegerJet w 1 3} {t b : ℂ}

/-- Five rows at the orders actually needed. The last two columns
occur only in their polarized combination. -/
structure Rows (X : ℕ → ℂ) : Prop where
  q0 : Gives X (Q 0) 0
  q1 : Gives X (Q 1) 0
  c2 : Gives X (C 2) 0
  c3 : Gives X (C 3) 0
  m2 : Gives X (M 2) 0
  m3 : Gives X (M 3) 0
  pair : Gives X leading 0

theorem Rows.final_zero {X : ℕ → ℂ} (h : Rows X) : Gives X last 0 := by
  have hp (p : Packed) : Gives X p (val X p) := fun _ => rfl
  have hi := gives_sub h.pair ((hp (times (sub (const 1) (sq (v 1))) (v 2))).mul
    (gives_sub h.m3 ((var X 2).mul h.c3)))
  rw [mul_zero,sub_zero,mul_zero,sub_zero] at hi
  exact hi

theorem Frame.equations (h : Frame J t b) (hh : Rows (env J t b)) :
    ∀ s ∈ steps, Gives (env J t b) s.eqn 0 := by
  intro s hs
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl)
  · exact hh.q0
  · exact h.ric_eq 0 (by decide)
  · exact h.wave_eq 1 (by decide)
  · exact h.wave_eq 2 (by decide)
  · exact hh.q1
  · exact h.ric_eq 1 (by decide)
  · exact hh.c2
  · exact hh.m2
  · exact h.ric_eq 2 (by decide)

namespace Case

structure Matches (z : Case) (r : ℚ) (t b : ℂ) : Prop where
  rate : (z.rd:ℂ)*r = z.r
  square : (z.td:ℂ)*t^2 = z.t2
  mode : if z.matched then 18*b = 5*t else b = 0

variable {z : Case} (hz : z.Matches (w.index u.k) t b)
include hz

theorem initial (J : IntegerJet w 1 3) : Valid (env J t b) z.before := by
  intro s hs
  simp only [before,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl
  · change Gives (env J t b) (const z.r) ((z.rd:ℂ)*((w.index u.k:ℂ)*1))
    rw [mul_one,hz.rate]
    exact Packed.num _ _
  have hm := hz.mode
  cases hb : z.matched
  · rw [hb] at hm
    simp only [Bool.false_eq_true,ite_false] at hm
    change Gives (env J t b) Coeffs.zeroP (((1:ℤ):ℂ)*(b*1))
    rw [hm,zero_mul,mul_zero]
    exact Coeffs.nil_gives _
  · simp only [hb,ite_true] at hm
    change Gives (env J t b) (times (const 5) (v 4)) (((18:ℤ):ℂ)*(b*1))
    rw [mul_one,Int.cast_ofNat,hm]
    have ht := (Packed.num (env J t b) 5).mul (var (env J t b) 4)
    rw [Int.cast_ofNat] at ht
    exact ht

theorem relations (J : IntegerJet w 1 3) : Valid (env J t b) z.after := by
  intro s hs
  simp only [after,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl
  · change Gives (env J t b) (const z.t2) ((z.td:ℂ)*(t*(t*1)))
    rw [mul_one,← pow_two,hz.square]
    exact Packed.num _ _
  · change Gives (env J t b) (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using Packed.num (env J t b) (-1)
  · change Gives (env J t b) (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
    exact Packed.num _ _

theorem read (hc : z.test = true) (h : Frame J t b) (hh : Rows (env J t b)) :
    (z.num:ℂ)*t*u.n^2/z.den = 0 := by
  have hr : Valid (env J t b) z.rules :=
    Eliminate.append (derive_valid (relations hz J) (initial hz J) (h.equations hh)) (relations hz J)
  have he := gives_sub ((Packed.num (env J t b) z.den).mul hh.final_zero)
    (((Packed.num (env J t b) (120*z.num)).mul (var _ 4)).mul (var _ 2).square)
  have hv := conclude hr he hc
  change (z.den:ℂ)*0 - ((↑(120*z.num:ℤ):ℂ)*t)*u.n^2 = 0 at hv
  rw [mul_zero,zero_sub,neg_eq_zero,Int.cast_mul,Int.cast_ofNat] at hv
  have he : (120:ℂ)*((z.num:ℂ)*t*u.n^2) = 0 := by
    rw [← hv]
    ring
  rw [(mul_eq_zero.mp he).resolve_left (by norm_num),zero_div]

end Case

end

end QS.ClockCurve.Curve.Divergent
