module

public import QS.Lib.ClockEndBalanceFullBounds
public import QS.Lib.ClockEndBalanceFullTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At any common order e up to 1/k, the Q equation gives the
indicial relation. At 1/k the M equation gives an independent pivot. -/

public section

namespace QS.ClockCurve.Curve.Full

open ActiveClock Slice.Lift Envelope Rates MomentField LaurentSeries IntermediateField

variable {u : Curve} {w : EndPlace u} {e x : Ser} {r a : ℂ}

theorem of_ratio (he : e ≠ 0) (h : x/e ∈ w.reg) : OrdGe w.o x (w.o e) := by
  by_cases hx : x = 0
  · exact Or.inl hx
  have hh := (w.mem.mp h).resolve_left (div_ne_zero hx he)
  rw [w.law.div hx he] at hh
  exact Or.inr (sub_nonneg.mp hh)

theorem ratio_zero {t : ℚ} (he : e ≠ 0) (h : OrdGe w.o x t) (ht : w.o e < t) :
    AtValue w (x/e) 0 := by
  rw [AtValue,map_zero,sub_zero]
  exact Higher.of_ge (w.law.ge_div h he) (by linarith)

theorem speed_val : speed.val (X u) = c (Complex.I*u.n) := by
  rw [speed,Form.val,Slice.Lift.J,Slice.Lift.n,Form.val,Form.val,j_val,n_val,map_mul]

theorem p_val : X u 5 = u.p := by rw [raw u (by decide) rfl]; rfl

theorem q_val : q.val (X u) =
    -2*c (Complex.I*u.n)*X u 19 + 6*c (Complex.I*u.n)*u.p + 2*derivative ℂ u.p := by
  have hd : X u 6 = derivative ℂ u.p := by
    rw [raw u (by decide) rfl]
    exact taylor_deriv _ _
  simp only [q,Form.sum,Form.prod,Form.val,speed_val,p_val,hd,Int.cast_neg,Int.cast_ofNat]
  ring

namespace Pole

variable (h : Pole w)
include h

theorem q_read (he : e ≠ 0) (hf : e ∈ u.E) (hl : 0 < w.o e) (hi : w.o e ≤ -w.o u.k)
    (hp : AtValue w (u.p/e) r) (ha : AtValue w (X u 19/e) a) :
    -a + (3+(w.index e:ℂ))*r = 0 := by
  have hh := h.slots false hi (by simpa using of_ratio he hp.regular)
    (by simpa using of_ratio he ha.regular)
  have hq := h.inputs.checked hl.le hi hh (rules_ok u h.sig) leadingQ u.four_rows.1.q
  rw [q_val] at hq
  have h₀ := ratio_zero he hq (by linarith)
  have h₁ := (((AtValue.fixed w (-2*(Complex.I*u.n))).mul ha).add
    ((AtValue.fixed w (6*(Complex.I*u.n))).mul hp)).add
    ((AtValue.fixed w 2).mul (hp.ratio_D u.state.2.2.2.2.1 hf he))
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc (6*c _),mul_div_assoc 2] at h₀
  rw [map_mul c (-2),map_mul c 6,map_neg,map_ofNat,map_ofNat] at h₁
  have hv := h₁.unique h₀
  rw [EndPlace.rate] at hv
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (mul_ne_zero Complex.I_ne_zero u.nn))
  linear_combination hv

theorem p_bound : OrdGe w.o u.p (-w.o u.k) := by
  by_cases hn : u.p = 0
  · exact Or.inl hn
  refine Or.inr (le_of_not_gt fun hv => ?_)
  have hf : AtValue w (u.p/u.p) 1 := by
    rw [div_self hn,AtValue,map_one,sub_self]
    exact Or.inl rfl
  have hq := h.q_read hn u.state.2.2.2.2.1 (h.quiet.resolve_left hn) hv.le hf
    (ratio_zero hn h.first hv)
  have he : w.index u.p = -3 := by
    have hb : (w.index u.p:ℂ) = -3 := by linear_combination hq
    exact_mod_cast hb
  rw [EndPlace.index,div_eq_iff w.pole.ne] at he
  linarith [w.pole,h.speed]

theorem m_read (he : e ≠ 0) (hl : 0 < w.o e) (hi : w.o e ≤ -w.o u.k)
    (hp : AtValue w (u.p/e) r) (ha : AtValue w (X u 19/e) a)
    (hq : a = 2*r) : r = 0 := by
  have hh := h.slots false hi (by simpa using of_ratio he hp.regular)
    (by simpa using of_ratio he ha.regular)
  have hm := h.inputs.checked hl.le hi hh (rules_ok u h.sig) leadingM u.four_rows.1.m
  have h₀ := ratio_zero he hm (by linarith)
  obtain ⟨z,hz⟩ : ∃ z, AtValue w (b.val (X u)) z := by
    refine ⟨18*(u.d.profiles.b 0 2 : ℂ)+9*(u.d.profiles.pp : ℂ),?_⟩
    have he : X u 27 = c (u.d.profiles.b 0 2 : ℂ) := by
      rw [raw u (by decide) rfl]; exact taylor_const _ _
    have he' : X u 37 = c (u.d.profiles.pp : ℂ) := by
      rw [raw u (by decide) rfl]; exact taylor_const _ _
    simpa only [b,Form.sum,Form.val,he,he',Int.cast_ofNat,map_add,map_mul,map_ofNat]
      using AtValue.fixed w (18*(u.d.profiles.b 0 2 : ℂ)+9*(u.d.profiles.pp : ℂ))
  have h₁ := (AtValue.fixed w (Complex.I*u.n)).mul (((hz.add (AtValue.fixed w 24)).mul ha).add
    ((((AtValue.fixed w (-2)).mul hz).add (AtValue.fixed w (-12))).mul hp))
  rw [m,Form.val,speed_val,Form.val,Form.val,Form.val,Form.val,Form.val,Form.val,Form.val,Form.val,
    Form.val,Form.val,Form.val,p_val] at h₀
  simp only [Int.cast_neg,Int.cast_ofNat,mul_div_assoc,add_div] at h₀
  simp only [map_neg,map_ofNat] at h₁
  have hv := (mul_eq_zero.mp (h₁.unique h₀)).resolve_left (mul_ne_zero Complex.I_ne_zero u.nn)
  rw [hq] at hv
  linear_combination hv/36

end Pole

end QS.ClockCurve.Curve.Full
