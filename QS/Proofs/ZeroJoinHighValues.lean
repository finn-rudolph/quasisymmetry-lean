module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two sizes relative to positive amplitudes going to zero. After dividing
by the amplitude, modes of order one are moderate and modes of order two
are negligible. A nonzero limiting value is cancellable on this scale. -/

@[expose] public section

namespace QS.Meridian.High

open Filter Topology

structure Size where
  F : ℕ → ℝ
  pos : ∀ k, 0 < F k
  zero : Tendsto F atTop (𝓝 0)

namespace Size

variable (b : Size)

def At (a : ℝ) (x : ℕ → ℂ) := ∀ᶠ k in atTop, ‖x k‖ ≤ b.F k ^ a
def Mod (x : ℕ → ℂ) := ∀ d : ℝ, 0 < d → b.At (-d) x
def Tiny (x : ℕ → ℂ) := ∃ d : ℝ, 0 < d ∧ b.At d x

variable {b} {a c : ℝ} {x y : ℕ → ℂ} {v : ℂ}

theorem rpow_limit (b : Size) (ha : 0 < a) : Tendsto (fun j => b.F j ^ a) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Real.zero_rpow ha.ne'] using
    (Real.continuousAt_rpow_const 0 a (.inr ha.le)).tendsto.comp b.zero

theorem At.weaken (h : b.At a x) (hc : c ≤ a) : b.At c x := by
  filter_upwards [h, b.zero.eventually (gt_mem_nhds zero_lt_one)] with k hk (hf : b.F k < 1)
  exact hk.trans (Real.rpow_le_rpow_of_exponent_ge (b.pos k) hf.le hc)

theorem At.mul (hx : b.At a x) (hy : b.At c y) : b.At (a+c) (x*y) := by
  filter_upwards [hx,hy] with k hk hl
  rw [Pi.mul_apply,norm_mul,Real.rpow_add (b.pos k)]
  exact mul_le_mul hk hl (norm_nonneg _) (Real.rpow_nonneg (b.pos k).le _)

theorem At.sum (hx : b.At a x) (hy : b.At a y) (hc : c < a) :
    b.At c (x+y) := by
  filter_upwards [hx,hy,(b.rpow_limit (sub_pos.mpr hc)).eventually
    (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with k hk hl (hf : b.F k ^ (a-c) < 1/2)
  refine (norm_add_le (x k) (y k)).trans ((add_le_add hk hl).trans ?_)
  have h := mul_le_mul_of_nonneg_right hf.le (Real.rpow_nonneg (b.pos k).le c)
  rw [← Real.rpow_add (b.pos k),sub_add_cancel] at h
  linarith only [h]

theorem At.neg (hx : b.At a x) : b.At a (-x) := by
  simpa only [At, Pi.neg_apply, norm_neg] using hx

theorem At.const {L : ℝ} (h : ∀ᶠ k in atTop, ‖x k‖ ≤ L * b.F k ^ a)
    (hc : c < a) : b.At c x := by
  have ht : Tendsto (fun k => L*b.F k^(a-c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := L)).mul (b.rpow_limit (sub_pos.mpr hc))
  filter_upwards [h,ht.eventually (gt_mem_nhds zero_lt_one)] with k hk (hf : L*b.F k^(a-c) < 1)
  refine hk.trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hf.le (Real.rpow_nonneg (b.pos k).le c)
  rwa [mul_assoc,← Real.rpow_add (b.pos k),sub_add_cancel,one_mul] at h₁

theorem Mod.of_bound {L : ℝ} (b : Size) (h : ∀ᶠ k in atTop, ‖x k‖ ≤ L) : b.Mod x :=
  fun _ hd => At.const (a := 0) (by simpa using h) (neg_lt_zero.mpr hd)

theorem Mod.of_lim (b : Size) (h : Tendsto x atTop (𝓝 v)) : b.Mod x :=
  .of_bound b (h.norm.eventually (gt_mem_nhds (lt_add_one ‖v‖)) |>.mono
    (fun _ hk => le_of_lt hk))

theorem Mod.add (hx : b.Mod x) (hy : b.Mod y) : b.Mod (x+y) :=
  fun d hd => (hx (d/2) (half_pos hd)).sum (hy (d/2) (half_pos hd)) (by linarith)

theorem Mod.neg (hx : b.Mod x) : b.Mod (-x) := fun _ hd => (hx _ hd).neg

theorem Mod.mul (hx : b.Mod x) (hy : b.Mod y) : b.Mod (x*y) := by
  intro d hd
  exact ((hx (d/2) (half_pos hd)).mul (hy (d/2) (half_pos hd))).weaken (by linarith)

theorem Mod.congr (h : b.Mod x) (e : x =ᶠ[atTop] y) : b.Mod y := by
  intro d hd
  filter_upwards [h d hd,e] with k hk he
  rwa [← he]

theorem Tiny.zero (b : Size) : b.Tiny 0 :=
  ⟨1,one_pos,Eventually.of_forall (fun k => by simp [le_of_lt (b.pos k)])⟩

theorem Tiny.congr (h : b.Tiny x) (e : x =ᶠ[atTop] y) : b.Tiny y := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [h,e] with k hk he
  rwa [← he]

theorem Tiny.add (hx : b.Tiny x) (hy : b.Tiny y) : b.Tiny (x+y) := by
  obtain ⟨a,ha,hx⟩ := hx
  obtain ⟨c,hc,hy⟩ := hy
  have h := lt_min ha hc
  exact ⟨_,half_pos h,(hx.weaken (min_le_left a c)).sum
    (hy.weaken (min_le_right a c)) (half_lt_self h)⟩

theorem Tiny.mul (hy : b.Tiny y) (hx : b.Mod x) : b.Tiny (x*y) := by
  obtain ⟨a,ha,hy⟩ := hy
  exact ⟨_,show 0 < -(a/2)+a by linarith,(hx _ (half_pos ha)).mul hy⟩

theorem Tiny.lim (hx : b.Tiny x) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨a,ha,h⟩ := hx
  exact squeeze_zero_norm' h (b.rpow_limit ha)

theorem Tiny.cancel (hx : Tendsto x atTop (𝓝 v)) (hv : v ≠ 0) (h : b.Tiny (x*y)) :
    b.Tiny y := by
  apply (h.mul (Mod.of_lim b (hx.inv₀ hv))).congr
  filter_upwards [hx.eventually (isOpen_ne.mem_nhds hv)] with k (hk : x k ≠ 0)
  exact inv_mul_cancel_left₀ hk _

theorem Tiny.root (n : ℕ) (h : b.Tiny (x^n)) : b.Tiny x := by
  by_cases hn : n = 0
  · rw [hn,pow_zero] at h
    exact (one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1:ℂ))) h.lim)).elim
  obtain ⟨a,ha,hx⟩ := h
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨a/n,by positivity,?_⟩
  filter_upwards [hx] with k hk
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.rpow_nonneg (b.pos k).le _) hn).mp
  rw [Pi.pow_apply,norm_pow] at hk
  rwa [← Real.rpow_mul_natCast (b.pos k).le,div_mul_cancel₀ _ hn'.ne']

end Size
end QS.Meridian.High
