module

public import QS.Lib.ClockCurveBranchDescent
public import QS.Lib.ClockCurveBranchFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Common rational approximations. The normalized order of a
rational function is an integer independent of the place. Thus
a rational remainder o(hⁿ) has a common coefficient at n+1. -/

@[expose] public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

noncomputable section

variable {u : Curve} {w : EndPlace u} {r : ℂ} {n m : ℕ} {x y : Ser}

abbrev rational (u : Curve) := adjoin ℂ {u.z}

theorem rational_E (h : x ∈ rational u) : x ∈ u.E :=
  u.mem_E.mpr (algebraic_of_mem h)

theorem rational_D (h : x ∈ rational u) : derivative ℂ x ∈ rational u := by
  refine laurentD.adjoin_mem (S := {u.z}) le_rfl (D_C_mem _) ?_ _ h
  rintro _ rfl
  rw [u.Dz]
  exact mul_mem (C_mem _ _) (mem_adjoin_simple_self _ _)

theorem rational_order (hx : x ∈ rational u) (hn : x ≠ 0) :
    ∃ k : ℤ, ∀ w : EndPlace u, w.o u.z = -1 → w.o x = k := by
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff ℂ _).mp hx
  have hp : p ≠ 0 := by intro h; rw [h,map_zero,zero_div] at hn; contradiction
  have hq : q ≠ 0 := by intro h; rw [h,map_zero,div_zero] at hn; contradiction
  refine ⟨(q.natDegree:ℤ)-p.natDegree,fun w hw => ?_⟩
  have ht (a : ℂ) (ha : a ≠ 0) : w.o (algebraMap ℂ Ser a) = 0 := by
    rw [algebraMap_C]; exact w.trivial _ ha
  obtain ⟨ha,h₁⟩ := w.law.ord_aeval ht u.nz hw hp
  obtain ⟨hb,h₂⟩ := w.law.ord_aeval ht u.nz hw hq
  rw [w.law.div ha hb,h₁,h₂]
  push_cast
  ring

theorem Beyond.mono (hx : Beyond u n x) (h : m ≤ n) : Beyond u m x :=
  fun w hw => (hx w hw).mono (by exact_mod_cast h)

theorem Beyond.add (hx : Beyond u n x) (hy : Beyond u n y) : Beyond u n (x+y) :=
  fun w hw => (hx w hw).add w.law (hy w hw)

theorem Beyond.sub (hx : Beyond u n x) (hy : Beyond u n y) : Beyond u n (x-y) :=
  fun w hw => (hx w hw).sub w.law (hy w hw)

theorem Beyond.smul (hx : Beyond u n x) (a : ℂ) : Beyond u n (c a*x) := by
  intro w hw
  rw [mul_comm]
  simpa only [add_zero] using (hx w hw).mul_ge w.law (w.mem.mp (w.const a))

theorem Beyond.D (hx : Beyond u n x) (hm : x ∈ u.E) : Beyond u n (derivative ℂ x) :=
  fun w hw => w.D_gt hm (hx w hw)

theorem clock_ord (hw : w.o u.z = -1) (hr : r ≠ 0) : w.o (clock u r) = 1 := by
  rw [clock_order w hr,hw,neg_neg]

theorem Beyond.coeff (hx : Beyond u n x) (hr : r ≠ 0) (hm : x ∈ rational u) :
    ∃ a : ℂ, Beyond u (n+1) (x-c a*clock u r^(n+1)) := by
  obtain ⟨v,hv⟩ := normalized u
  have h₀ : v.o (clock u r^(n+1)) = (n:ℚ)+1 := by
    rw [v.law.pow (clock_ne u hr),clock_ord hv hr,mul_one,Nat.cast_succ]
  have h₁ : OrdGe v.o x (v.o (clock u r^(n+1))) := by
    by_cases hn : x = 0
    · exact Or.inl hn
    obtain ⟨k,hk⟩ := rational_order hm hn
    have hh := (hx v hv).resolve_left hn
    rw [hk v hv] at hh
    right
    rw [h₀,hk v hv]
    have hh' : (n:ℤ) < k := by exact_mod_cast hh
    exact_mod_cast (show (n:ℤ)+1 ≤ k by omega)
  obtain ⟨a,ha⟩ := residue (pow_mem (clock_E u r) (n+1))
    (pow_ne_zero _ (clock_ne u hr)) (rational_E hm) h₁
  rw [h₀] at ha
  refine ⟨a,fun w hw => ?_⟩
  by_cases hn : x-c a*clock u r^(n+1) = 0
  · exact Or.inl hn
  obtain ⟨k,hk⟩ := rational_order
    (sub_mem hm (mul_mem (C_mem _ _) (pow_mem (clock_mem u r) _))) hn
  right
  rw [Nat.cast_succ,hk w hw,← hk v hv]
  exact ha.resolve_left hn

theorem clock_pow_D (hr : r ≠ 0) (n : ℕ) :
    derivative ℂ (clock u r^n) = c ((n:ℂ)*rate u)*clock u r^n := by
  induction n with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,map_zero]
    simpa only [map_one] using (derivative_C (1:ℂ))
  | succ n ih =>
    rw [pow_succ,derivative_mul,ih,clock_D u hr]
    simp only [Nat.cast_succ,map_mul,map_add,map_natCast,map_one]
    ring

/-- On errors past 2, the operator D - 2λ preserves exact order. -/
theorem Beyond.invert (hx : Beyond u 2 x) (hm : x ∈ u.E)
    (hd : Beyond u n (derivative ℂ x-c (2*rate u)*x)) : Beyond u n x := by
  intro w hw
  by_cases hn : x = 0
  · exact Or.inl hn
  right
  by_contra! hle
  have he := (hx w hw).resolve_left hn
  have hh := ((hd w hw).mono hle).mul_ge w.law (OrdGe.of_eq (w.law.inv hn))
  rw [add_neg_cancel,sub_mul,mul_inv_cancel_right₀ hn,← div_eq_mul_inv] at hh
  have ht : w.small (c (2*rate u - EndPlace.rate u (w.index x))) := by
    rw [map_sub]
    simpa only [sub_sub_sub_cancel_left] using (w.log_near hm hn).sub hh
  have hs := sub_eq_zero.mp ht.const_zero
  rw [rate,EndPlace.rate,EndPlace.index,hw] at hs
  have hs' : (w.o x:ℂ) = 2 := by
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero u.nn)
    push_cast at hs
    linear_combination hs
  have hs'' : w.o x = 2 := by exact_mod_cast hs'
  norm_num [hs''] at he

theorem Beyond.solve (hx : Beyond u n x) (hm : x ∈ u.E) (hn : 2 ≤ n) (hr : r ≠ 0)
    (hy : y ∈ rational u)
    (he : Beyond u (n+1) (derivative ℂ x-c (2*rate u)*x-y)) :
    ∃ a : ℂ, Beyond u (n+1) (x-c a*clock u r^(n+1)) := by
  have hh : Beyond u n y := by
    simpa only [sub_sub_cancel] using ((hx.D hm).sub (hx.smul (2*rate u))).sub
      (he.mono (Nat.le_succ n))
  obtain ⟨b,hb⟩ := hh.coeff hr hy
  have hi : (n:ℂ)+1-2 ≠ 0 := by
    have hh' : (n:ℂ)+1 ≠ 2 := by exact_mod_cast (show n+1 ≠ 2 by omega)
    exact sub_ne_zero.mpr hh'
  have hr' : rate u ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn
  let a := b/(((n:ℂ)+1-2)*rate u)
  have ha : a*(((n:ℂ)+1-2)*rate u) = b := div_mul_cancel₀ _ (mul_ne_zero hi hr')
  refine ⟨a,Beyond.invert ?_ (sub_mem hm (mul_mem (C_mem _ _) (pow_mem (clock_E u r) _))) ?_⟩
  · apply (hx.mono hn).sub
    apply Beyond.smul
    intro w hw
    right
    rw [w.law.pow (clock_ne u hr),clock_ord hw hr,mul_one]
    exact_mod_cast (show 2 < n+1 by omega)
  · convert he.add hb using 1
    rw [map_sub,derivative_mul,derivative_C,clock_pow_D hr,← ha]
    simp only [Nat.cast_succ,map_natCast,map_mul,map_add,map_sub,map_one,map_ofNat]
    ring

end
end QS.ClockCurve.Curve.Branch
