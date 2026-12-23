module

public import QS.Lib.ClockUnitPlaceOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Derivatives of a scaled variable, including vanishing leading coefficient. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

theorem iter_mem (hx : x ∈ u.E) (i : ℕ) : (derivative ℂ)^[i] x ∈ u.E := by
  induction i with
  | zero => exact hx
  | succ i ih => rw [Function.iterate_succ_apply']; exact u.E_closed _ ih

/-- Rising factorial with the coefficient of the logarithmic derivative. -/
def jet (μ d A : ℂ) : ℕ → ℂ
  | 0 => A
  | i+1 => jet μ d A i * ((d+i)*μ)

theorem jet_zero (μ d : ℂ) (i : ℕ) : jet μ d 0 i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [jet,ih,zero_mul]

namespace Chart

variable (w : Chart u v)

theorem step (hx : x ∈ u.E) (h : At v (x*r) a)
    (hs : At v (s/w.t) μ) {d : ℂ} (hd : a ≠ 0 → μ ≠ 0 → d = w.wt x) :
    At v (derivative ℂ x * (r*s)) (a*(d*μ)) := by
  by_cases hn : x = 0
  · subst x
    rw [zero_mul] at h
    have hz : a = 0 := h.eq (At.zero.mpr (Or.inl rfl))
    rw [hz,zero_mul,map_zero,zero_mul,At.zero]
    exact Or.inl rfl
  convert h.mul ((w.log hx hn).mul hs) using 1
  · have ht := w.nt
    field_simp
  · by_cases ha : a = 0
    · simp [ha]
    by_cases hm : μ = 0
    · simp [hm]
    rw [hd ha hm]

theorem jets (hx : x ∈ u.E) (h : At v (x*r) a) (hs : At v (s/w.t) μ)
    {d : ℂ} (hd : μ ≠ 0 → (v.o r : ℂ) = d * (w.θ:ℂ)) (hr : r ≠ 0) (hn : s ≠ 0)
    (i : ℕ) : At v ((derivative ℂ)^[i] x * (r*s^i)) (jet μ d a i) := by
  induction i with
  | zero => rw [jet,Function.iterate_zero_apply,pow_zero,mul_one]; exact h
  | succ i ih =>
    rw [jet,Function.iterate_succ_apply',pow_succ,← mul_assoc r]
    apply w.step (iter_mem hx i) ih hs
    intro ha hm
    specialize hd hm
    have ho := ih.unit ha
    obtain ⟨hl,ht⟩ := mul_ne_zero_iff.mp ho.1
    have he := ho.2
    rw [v.law.mul _ _ hl ht,v.law.mul _ _ hr (pow_ne_zero i hn),v.law.pow hn] at he
    have hst := (hs.unit hm).2
    rw [v.law.div hn w.nt,w.ot] at hst
    rw [sub_eq_zero.mp hst] at he
    have hθ : (w.θ:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr w.pos.ne'
    rw [wt,Rat.cast_neg,Rat.cast_div,← neg_div,eq_div_iff hθ]
    rw [add_mul,← hd,← Rat.cast_natCast,← Rat.cast_mul,← Rat.cast_add,← Rat.cast_neg]
    congr 1
    linarith

theorem tk (hk : v.o u.k = 0) : At v (w.t * u.P) 0 := by
  have he := w.log u.state.1 u.nk
  simpa only [P,← mul_div_assoc,wt,hk,zero_div,neg_zero,Rat.cast_zero] using he

theorem tD (hx : x ∈ u.E) (hr : x ∈ v.reg) : At v (derivative ℂ x * w.t) 0 := by
  obtain ⟨z,hz⟩ := w.residue hx hr
  have hf : At v (x*1) z := by simpa using hz
  have hh := w.step hx hf (show At v (w.t/w.t) 1 by rw [div_self w.nt]; exact At.one _)
    (d := 0) (by intro h _; rw [wt,(hz.unit h).2]; simp)
  simpa only [one_mul,zero_mul,mul_zero] using hh

theorem tDz (hx : x ∈ u.E) (h : At v (x*r) a) (hr : r ≠ 0)
    (hd : (v.o r : ℂ) = b * (w.θ:ℂ)) :
    At v (derivative ℂ x * (r*w.t)) (a*b) := by
  simpa only [mul_one] using w.step hx h
    (show At v (w.t/w.t) 1 by rw [div_self w.nt]; exact At.one _) (d := b) (by
      intro ha _
      obtain ⟨hn,ho⟩ := h.unit ha
      rw [v.law.mul _ _ (mul_ne_zero_iff.mp hn).1 hr] at ho
      have hθ : (w.θ:ℂ) ≠ 0 := Rat.cast_ne_zero.mpr w.pos.ne'
      rw [wt,Rat.cast_neg,Rat.cast_div,← neg_div,eq_div_iff hθ,← hd,← Rat.cast_neg]
      congr 1
      linarith)

theorem tE : w.t ∈ u.E := by
  have hz : u.z ∈ u.E := u.mem_E.mpr (algebraic_of_mem (mem_adjoin_simple_self _ _))
  exact div_mem (neg_mem (sub_mem hz (memC u _))) (u.E_closed _ hz)

theorem scale (h : At v (s/w.t) μ) (hn : s ≠ 0) (hm : μ ≠ 0) :
    v.o s = w.θ := by
  have he := (h.unit hm).2
  rw [v.law.div hn w.nt,w.ot] at he
  exact sub_eq_zero.mp he

theorem tt : At v (w.t/w.t) 1 := by rw [div_self w.nt]; exact At.one _

theorem Dt : At v (derivative ℂ w.t) (-1) := by
  have he := w.log w.tE w.nt
  rw [mul_comm,mul_div_cancel_right₀ _ w.nt,wt,w.ot,div_self w.pos.ne',
    Rat.cast_neg,Rat.cast_one] at he
  exact he

end Chart

theorem ord_add (hx : x ≠ 0) (hy : y ≠ 0) (h : v.small (x*y)) :
    0 < v.o x + v.o y := by
  simpa only [v.law.mul _ _ hx hy] using h.resolve_left (mul_ne_zero hx hy)

theorem reg_scale (hx : x ∈ v.reg) (h : v.small s) : At v (x*s) 0 :=
  At.zero.mpr (by rw [mul_comm]; exact h.mul hx)

theorem ord_pos (hx : x ≠ 0) (h : v.small x) : 0 < v.o x := h.resolve_left hx

theorem div_reg (hy : y ≠ 0) (h : v.o y ≤ v.o x) : x/y ∈ v.reg := by
  by_cases hx : x = 0
  · rw [hx,zero_div]; exact v.reg.zero_mem
  exact Or.inr (by rw [v.law.div hx hy]; exact sub_nonneg.mpr h)

theorem unit_div (hy : y ≠ 0) (h : v.o y = v.o x) (hx : x ≠ 0) :
    v.o (x/y) = 0 := by rw [v.law.div hx hy,h,sub_self]

theorem ex_ne (h : ¬ v.small x) : x ≠ 0 := fun he => h (Or.inl he)

theorem inv_small (hx : x ∉ v.reg) : v.small x⁻¹ := v.small_inv (pole hx).2

theorem ne_div (h : ¬ v.small (x/y)) : x ≠ 0 ∧ y ≠ 0 := div_ne_zero_iff.mp (ex_ne h)

theorem mul_sm (hs : v.small s) (hx : x ∈ v.reg) : v.small (x*s) := by
  rw [mul_comm]; exact hs.mul hx

end

end QS.ClockCurve.Curve.UnitPlace
