module

public import QS.Lib.IndependentClockExclusionSmoothEuler
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.CharP.IntermediateField

/-! First variations of order n+1 ordinary derivatives. The indicated
range for s is −1 < s < 0. The indicial rate is n+1+s. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField Parameter TrivSqZeroExt

noncomputable section

variable {u : Site} {n : ℕ} {s : ℚ} {x y : Ser} {a b : DualNumber Ser}

structure Probe (u : Site) (n : ℕ) (s : ℚ) (x : Ser) (a : DualNumber Ser) : Prop where
  smooth : u.Smooth n x
  base : Higher u.o (x-a.fst) 0
  bound : OrdGe u.o (nth (n+1) x) s
  app : Higher u.o (nth (n+1) x-a.snd) s

namespace Probe

theorem at_zero (h : u.Probe n s 0 a) : Higher u.o a.snd s := by
  have hh := h.app.neg u.ho
  rwa [nth_zero',zero_sub,neg_neg] at hh

theorem top (h : u.Probe n s x a) : OrdGe u.o a.fst 0 := by
  simpa only [sub_sub_cancel] using u.ho.ge_sub h.smooth.bound h.base.ge

theorem size (h : u.Probe n s x a) : OrdGe u.o a.snd s := by
  simpa only [sub_sub_cancel] using u.ho.ge_sub h.bound h.app.ge

theorem fixed (hs : s < 0) (h : u.Smooth (n+1) x) : u.Probe n s x ⟨x,0⟩ :=
  ⟨h.prev,.inl (sub_self _),(h _ le_rfl).mono hs.le,by
    change Higher _ (_-0) _
    rw [sub_zero]; exact Higher.of_ge (h _ le_rfl) hs⟩

theorem number (u : Site) (n : ℕ) (hs : s < 0) (m : ℤ) : u.Probe n s m m := by
  have hh : u.Smooth (n+1) (m:Ser) := u.clock_smooth (intCast_mem _ _) _
  have he : (m : DualNumber Ser) = ⟨(m:Ser),0⟩ := TrivSqZeroExt.ext (fst_intCast m) (snd_intCast m)
  rw [he]
  exact fixed hs hh

theorem zero (u : Site) (n : ℕ) (hs : s < 0) : u.Probe n s 0 0 := by
  simpa only [Int.cast_zero] using number u n hs 0

theorem one (u : Site) (n : ℕ) (hs : s < 0) : u.Probe n s 1 1 := by
  simpa only [Int.cast_one] using number u n hs 1

theorem add (h : u.Probe n s x a) (k : u.Probe n s y b) : u.Probe n s (x+y) (a+b) := by
  refine ⟨h.smooth.add k.smooth,?_,?_,?_⟩
  · rw [fst_add]
    convert h.base.add u.ho k.base using 1
    ring
  · rw [nth_add]
    exact u.ho.ge_add h.bound k.bound
  rw [nth_add,snd_add]
  convert h.app.add u.ho k.app using 1
  ring

theorem mul (h : u.Probe n s x a) (k : u.Probe n s y b) (hs : s < 0) :
    u.Probe n s (x*y) (a*b) := by
  have hh := Higher.of_ge (h.smooth.product_error k.smooth) hs
  have he : Higher u.o (nth (n+1) (x*y)-(a*b).snd) s := by
    have h₁ := (raise h.app k.top).add u.ho (improve k.base h.bound)
    have h₂ := (raise k.app h.top).add u.ho (improve h.base k.bound)
    rw [DualNumber.snd_mul]
    convert (hh.add u.ho h₁).add u.ho h₂ using 1
    ring
  refine ⟨h.smooth.mul k.smooth,?_,?_,he⟩
  · rw [fst_mul]
    convert (raise h.base k.smooth.bound).add u.ho (raise k.base h.top) using 1
    ring
  have hb : OrdGe u.o (a*b).snd s := by
    rw [DualNumber.snd_mul]
    exact u.ho.ge_add ((u.ho.ge_mul h.top k.size).mono (by simp))
      ((u.ho.ge_mul h.size k.top).mono (by simp))
  simpa only [sub_add_cancel] using u.ho.ge_add he.ge hb

theorem pow (h : u.Probe n s x a) (hs : s < 0) (j : ℕ) : u.Probe n s (x^j) (a^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact one u n hs
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul h hs

theorem deriv (h : u.Probe n s x a) (t : Parameter u) (hv : u.Smooth n (u.P*t.z))
    (hs : s < 0) (hm : x ∈ u.E) :
    u.Probe n s (t.δ x) ⟨0,-((s+(n:ℚ)+1:ℚ):Ser)*a.snd⟩ := by
  let r := s+(n:ℚ)+1
  have hh := t.δ_coefficient hs h.smooth hv hm h.bound
  have he := raise h.app (u.bounded (u.rational r))
  have ha : Higher u.o (nth (n+1) (t.δ x)- -(r:Ser)*a.snd) s := by
    convert hh.sub u.ho he using 1
    unfold r
    ring
  refine ⟨t.δ_smooth hm h.smooth hv,?_,?_,ha⟩
  · change Higher _ (_-0) _
    rw [sub_zero]
    exact t.δ_bound hm h.smooth.bound
  have hb := (u.ho.ge_mul (u.ho.ge_neg (u.bounded (u.rational r))) h.size).mono (by simp : s ≤ 0+s)
  simpa only [sub_add_cancel] using u.ho.ge_add ha.ge hb

end Probe
end
end QS.ClockExclusion.Site
