module

public import QS.Lib.ClockEndBalanceWeight
public import QS.Lib.ClockCurveExclusionTiltPole
import QS.Lib.ActiveClockFieldInfinity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The steep ray when k grows

Divide Y by K and the first two pairs by K² and K³. On these inputs
the three top forms are exactly those for unit curvature with k set
to one. In particular the same strict improvement works even when the
growth rates of the pairs have not yet been compared with the clock.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open ActiveClock LaurentSeries MomentField Cert RowLift IntermediateField Slice

noncomputable section

variable {u : Curve} {w : EndPlace u} {t : ℚ}

namespace Cap

def large (i : ℕ) : ℤ :=
  if i = 0 then 1 else if i = 1 then -1 else if i < 12 then 0
  else if i < 19 then 2 else if i < 21 then 4 else if i < 23 then 6 else 0

def inputs (u : Curve) := scaled u large (masked u.d u.s)

def face (u : Curve) (i : ℕ) :=
  if i = 5 then u.x else if i = 12 then -(u.x^2)/(2*c u.n)
  else if i = 21 then 0 else inputs u i

def legal (n : ℕ) (d : ℤ) (p : CPoly) :=
  p.all (bound large d) && decide (leading n (cut large d p) = leading n p)

theorem q : legal 6 4 jet_Q2_0 = true := by decide +kernel
theorem c₃ : legal 9 6 jet_C32_0 = true := by decide +kernel
theorem m : legal 10 6 jet_Q3_0 = true := by decide +kernel

theorem top {d : ℤ} {p : CPoly} {n : ℕ} {f : Form} {x : ℕ → Ser}
    (hk : w.o u.k < 0) (ht : t < 0) (h : ∀ i, Initial w.o (inputs u i) (x i) (wt i*t))
    (hb : legal n d p = true) (hf : Form.check n p f = true)
    (he : eval (jetVars u.d u.s) p = 0) :
    Higher w.o (f.val x) (n*t) := by
  obtain ⟨hn,hs,h₂₃,h₂₄⟩ := Form.check_sound hf x
  have h0 : eval (masked u.d u.s) p = 0 := by
    refine (eval_match ?_).trans he
    intro i hi
    unfold masked
    rw [ite_eq_right]
    rintro (rfl | rfl)
    · exact hi h₂₃
    · exact hi h₂₄
  obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hb
  rw [← hs]
  exact steep hk ht h h₁ hn (of_decide_eq_true h₂) h0

theorem scaled_nat (u : Curve) (m : ℕ) (x : Ser) : scale u m x = x/u.k^m := by
  rw [scale,zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem scaled_zero (u : Curve) (x : Ser) : scale u 0 x = x := by
  rw [scale,neg_zero,zpow_zero,mul_one]

theorem k (u : Curve) : inputs u 0 = 1 := by
  change scale u (1:ℕ) u.k = _
  rw [scaled_nat,pow_one,div_self u.nk]

theorem ki (u : Curve) : inputs u 1 = 1 := by
  change scale u (-1) (jetVars u.d u.s 1) = _
  rw [scale,neg_neg,zpow_one,jet_k_inv u.hr u.hs]
  exact inv_mul_cancel₀ u.nk

theorem none {i : ℕ} (h : (2 ≤ i ∧ i < 12) ∨ 25 ≤ i) :
    inputs u i = jetVars u.d u.s i := by
  unfold inputs scaled masked
  rw [show large i = 0 by unfold large; split_ifs <;> omega,scaled_zero,ite_eq_right (by omega)]

theorem a (u : Curve) : inputs u 19 = u.cosMode 1 1/u.k^4 :=
  scaled_nat u 4 _
theorem b (u : Curve) : inputs u 20 = u.sinMode 1 1/u.k^4 :=
  scaled_nat u 4 _
theorem c₂ (u : Curve) : inputs u 21 = u.cosMode 2 2/u.k^6 :=
  scaled_nat u 6 _
theorem d₂ (u : Curve) : inputs u 22 = u.sinMode 2 2/u.k^6 :=
  scaled_nat u 6 _

end Cap

namespace EndPlace

variable (v : EndPlace u)

theorem norm_ge {x : Ser} (j : ℕ) :
    OrdGe v.o (x/u.k^j) t ↔ OrdGe v.o x (t+j*v.o u.k) := by
  by_cases hn : x = 0
  · rw [hn,zero_div]; exact iff_of_true (OrdGe.zero _) (OrdGe.zero _)
  simp only [OrdGe,div_ne_zero hn (pow_ne_zero j u.nk),hn,false_or,
    v.law.div hn (pow_ne_zero j u.nk),v.law.pow u.nk,le_sub_iff_add_le]

theorem norm_gt {x : Ser} (j : ℕ) :
    Higher v.o (x/u.k^j) t ↔ Higher v.o x (t+j*v.o u.k) := by
  by_cases hn : x = 0
  · rw [hn,zero_div]; exact iff_of_true (Higher.zero _ _) (Higher.zero _ _)
  simp only [Higher,div_ne_zero hn (pow_ne_zero j u.nk),hn,false_or,
    v.law.div hn (pow_ne_zero j u.nk),v.law.pow u.nk,lt_sub_iff_add_lt]

theorem normalized_phase {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) (d : ℕ) :
    OrdGe v.o (u.cosMode j m/u.k^d) t ↔ OrdGe v.o (u.sinMode j m/u.k^d) t := by
  rw [v.norm_ge,v.norm_ge,v.phase_bounds hj hm]

theorem normalized_Y (hk : v.o u.k < 0) (ht : t < 0) (hx : OrdGe v.o u.x t) :
    Initial v.o (u.Y/u.K) (-(u.x^2)/(2*c u.n)) (2*t) := by
  have hn := mul_ne_zero two_ne u.cn
  have ho : v.o (2*c u.n) = 0 := by rw [v.law.mul _ _ two_ne u.cn,v.ord_two,v.ord_n,zero_add]
  have he : c u.n ^ 2 * (1 - u.K⁻¹ ^ 2) ∈ v.reg :=
    v.reg.mul_mem (v.reg.pow_mem (v.const _) _)
      (v.reg.sub_mem v.reg.one_mem (v.reg.pow_mem (v.inv_K hk).regular _))
  have hb := Higher.of_ge (v.toPlace.mem.mp he) (by linarith : 2*t < 0)
  have hd := Higher.of_ge (v.D_ge u.state.2.2.2.1 hx) (by linarith : 2*t < t)
  have h₀ := hd.sub v.law hb
  rw [u.Dx,show ∀ a b d : Ser, a + b + d - b = a + d by intros; ring] at h₀
  refine ⟨v.cancel hn ho ?_,Higher.cancel v.law hn ho ?_⟩
  · have h₂ : OrdGe v.o (u.x ^ 2) (2*t) := by simpa using v.law.ge_pow hx 2
    convert v.law.ge_sub h₀.ge h₂ using 1
    ring
  · convert h₀ using 1
    rw [mul_sub,mul_div_cancel₀ _ hn]
    ring

end EndPlace

end

end QS.ClockCurve.Curve
