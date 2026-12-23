module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Complex.Basic

/-! Along a sequence with positive departure maxima tending to zero,
order k means O(F^b) for every b < k. In particular order zero absorbs fixed
polynomials in a frequency that grows slower than every inverse power of F. -/

@[expose] public section

namespace QS.FrontierSeq

open Set Filter Topology Asymptotics

structure Scale where
  F : ℕ → ℝ
  pos : ∀ i, 0 < F i
  lim : Tendsto F atTop (𝓝 0)

/-- Sequential order with an arbitrarily small exponent loss. -/
def Scale.Ord (s : Scale) (k : ℝ) (f : ℕ → ℂ) : Prop :=
  ∀ b : ℝ, b < k → f =O[atTop] fun i => s.F i ^ b

namespace Scale

variable {s : Scale} {f g : ℕ → ℂ} {k a b : ℝ}

theorem le_one (s : Scale) : ∀ᶠ i in atTop, s.F i ≤ 1 :=
  s.lim.eventually (ge_mem_nhds zero_lt_one)

theorem powers (s : Scale) (h : b ≤ a) :
    (fun i => s.F i ^ a) =O[atTop] (fun i => s.F i ^ b) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [s.le_one] with i hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (s.pos i).le _),
    abs_of_nonneg (Real.rpow_nonneg (s.pos i).le _),one_mul]
  exact Real.rpow_le_rpow_of_exponent_ge (s.pos i) hi h

theorem ord (h : f =O[atTop] fun i => s.F i ^ k) : s.Ord k f :=
  fun _ hb => h.trans (s.powers hb.le)

theorem bounded (s : Scale) {C : ℝ} (h : ∀ᶠ i in atTop, ‖f i‖ ≤ C) : s.Ord 0 f := by
  apply ord
  exact IsBigO.of_bound C (h.mono fun i hi => by simpa using hi)

theorem limit (s : Scale) {c : ℂ} (h : Tendsto f atTop (𝓝 c)) : s.Ord 0 f := by
  apply ord
  simpa using h.isBigO_one ℝ

theorem const (s : Scale) (c : ℂ) : s.Ord 0 (fun _ => c) := s.limit tendsto_const_nhds

theorem zero (s : Scale) (k : ℝ) : s.Ord k (fun _ => 0) := by
  apply ord
  exact IsBigO.of_bound 0 (Eventually.of_forall fun _ => by simp)

theorem Ord.weaken (hf : s.Ord k f) (h : a ≤ k) : s.Ord a f :=
  fun _ hb => hf _ (hb.trans_le h)

theorem Ord.congr (hf : s.Ord k f) (h : f =ᶠ[atTop] g) : s.Ord k g :=
  fun _ hb => (hf _ hb).congr' h EventuallyEq.rfl

theorem Ord.add (hf : s.Ord k f) (hg : s.Ord k g) : s.Ord k (fun i => f i + g i) :=
  fun _ hb => (hf _ hb).add (hg _ hb)

theorem Ord.sub (hf : s.Ord k f) (hg : s.Ord k g) : s.Ord k (fun i => f i - g i) :=
  fun _ hb => (hf _ hb).sub (hg _ hb)

theorem Ord.neg (hf : s.Ord k f) : s.Ord k (fun i => -f i) :=
  fun _ hb => (hf _ hb).neg_left

theorem Ord.const_mul (hf : s.Ord k f) (c : ℂ) : s.Ord k (fun i => c * f i) :=
  fun _ hb => (hf _ hb).const_mul_left _

theorem Ord.mul (hf : s.Ord a f) (hg : s.Ord b g) : s.Ord (a+b) (fun i => f i * g i) := by
  intro c hc
  let δ := (a+b-c)/2
  have h := (hf (a-δ) (by unfold δ; linarith)).mul (hg (b-δ) (by unfold δ; linarith))
  refine h.congr_right fun i => ?_
  rw [← Real.rpow_add (s.pos i), show a - δ + (b - δ) = c by unfold δ; ring]

theorem Ord.left (hf : s.Ord k f) (hg : s.Ord 0 g) : s.Ord k (fun i => g i * f i) :=
  (hg.mul hf).weaken (by simp)

theorem Ord.right (hf : s.Ord k f) (hg : s.Ord 0 g) : s.Ord k (fun i => f i * g i) :=
  (hf.mul hg).weaken (by simp)

theorem Ord.pow (hf : s.Ord 0 f) (n : ℕ) : s.Ord 0 (fun i => f i ^ n) := by
  induction n with
  | zero => simpa using s.const 1
  | succ n ih => simp only [pow_succ]; exact ih.right hf

theorem sum {ι : Type} (t : Finset ι) {f : ι → ℕ → ℂ}
    (h : ∀ j ∈ t, s.Ord k (f j)) : s.Ord k (fun i => ∑ j ∈ t, f j i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using s.zero k
  | @insert j t hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih fun l hl => h _ (Finset.mem_insert_of_mem hl))

theorem Ord.tendsto (hf : s.Ord k f) (hk : 0 < k) : Tendsto f atTop (𝓝 0) := by
  have h := (Real.continuousAt_rpow_const 0 (k/2) (Or.inr (half_pos hk).le)).tendsto.comp s.lim
  rw [Real.zero_rpow (half_pos hk).ne'] at h
  exact (hf _ (half_lt_self hk)).trans_tendsto h

theorem Ord.norm_le (hf : s.Ord k f) (h : b < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ‖f i‖ ≤ C * s.F i ^ b := by
  obtain ⟨C,hC,H⟩ := (hf _ h).exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [H.bound] with i hi
  rwa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (s.pos i).le _)] at hi

theorem ord_of_bound (h : ∀ b : ℝ, b < k →
     ∃ C : ℝ, ∀ᶠ i in atTop, ‖f i‖ ≤ C * s.F i ^ b) : s.Ord k f := by
  intro b hb
  obtain ⟨C,hC⟩ := h b hb
  refine IsBigO.of_bound C ?_
  filter_upwards [hC] with i hi
  rwa [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (s.pos i).le _)]

end Scale

end QS.FrontierSeq
