module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Analysis.Calculus.MeanValue

/-! Interpolation on shrinking domains. Physical slabs at joins and coordinate strips at a flat
frontier have a common inward cone. On either domain a difference quotient with second
derivative error retains n/(n+2) of the exponent after n iterations. All bounds are uniform
over an arbitrary family of signals. Use a constant family for one signal. -/

@[expose] public section

namespace QS.JoinInterpolation

open Set Filter Topology
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {D : ℝ → Set X} {F : ℝ → ℝ} {a b c : ℝ}

/-- The directions v + w point into the slab for times up to ε/4. -/
def Cone (D : ℝ → Set X) : Prop :=
  ∃ M > 0, ∃ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε,
    ∃ v : X, ‖v‖ ≤ M ∧ ∀ w : X, ‖w‖ ≤ δ → ∀ t ∈ Icc 0 (ε / 4),
      segment ℝ x (x + t • (v + w)) ⊆ D ε

/-- Slab sizes below every power on small slabs. -/
structure Rapid (F : ℝ → ℝ) : Prop where
  nonneg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 ≤ F τ
  small : ∀ n : ℕ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), F τ ≤ τ ^ n

theorem Rapid.le_one {F : ℝ → ℝ} (h : Rapid F) : ∀ᶠ τ in 𝓝[>] (0 : ℝ), F τ ≤ 1 := by
  simpa using h.small 0

theorem Rapid.mesh {F : ℝ → ℝ} (h : Rapid F) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), F τ ^ a ≤ τ / 4 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / a)
  have hn' := (div_lt_iff₀ ha).mp hn
  filter_upwards [self_mem_nhdsWithin, h.small n, h.nonneg,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))]
    with τ (hτ : 0 < τ) hF hF0 (he : τ < 1 / 4)
  calc F τ ^ a ≤ (τ ^ n) ^ a := Real.rpow_le_rpow hF0 hF ha.le
    _ = τ ^ ((n : ℝ) * a) := by rw [Real.rpow_mul hτ.le, Real.rpow_natCast]
    _ ≤ τ ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hτ (by linarith) hn'.le
    _ ≤ τ / 4 := by rw [Real.rpow_two]; nlinarith

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : X → E}

/-- A directional derivative from a difference with a second-derivative error. -/
theorem directional_bound {W : Set X} {x v : X} {t M A B : ℝ}
    (hs : ∀ y ∈ W, ContDiffAt ℝ ∞ g y)
    (hA : ∀ y ∈ W, ‖g y‖ ≤ A) (hB : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B)
    (hB₀ : 0 ≤ B) (ht : 0 < t) (hv : ‖v‖ ≤ M)
    (hseg : segment ℝ x (x + t • v) ⊆ W) :
    ‖fderiv ℝ g x v‖ ≤ 2 * A / t + B * M ^ 2 * t := by
  let y := x + t • v
  have hxy : y - x = t • v := add_sub_cancel_left _ _
  have hn : ‖y - x‖ ≤ t * M := by
    rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hv ht.le
  have hc : Convex ℝ (segment ℝ x y) := convex_segment x y
  have h₁ := left_mem_segment ℝ x y
  have h₂ := right_mem_segment ℝ x y
  have hL : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ g z - fderiv ℝ g x‖ ≤ B * (t * M) := by
    intro z hz
    exact (hc.norm_image_sub_le_of_norm_fderiv_le
      (fun u hu => ((hs u (hseg hu)).fderiv_right (m := ∞) (by simp)).differentiableAt
        (by simp))
      (fun _ hu => hB _ (hseg hu)) h₁ hz).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le_of_mem_segment hz).trans hn) hB₀)
  have hr := hc.norm_image_sub_le_of_norm_fderiv_le'
    (fun z hz => (hs z (hseg hz)).differentiableAt (by simp)) hL h₁ h₂
  have hM := (norm_nonneg _).trans hv
  have hb := hr.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have ha := (norm_sub_le (g y) (g x)).trans (add_le_add (hA y (hseg h₂)) (hA x (hseg h₁)))
  have hle := (norm_sub_le (g y - g x) (g y - g x - fderiv ℝ g x (y - x))).trans
    (add_le_add ha hb)
  rw [sub_sub_cancel, hxy, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hle
  rw [← sub_le_iff_le_add, le_div_iff₀ ht]
  linarith only [hle]

/-- The full first derivative from directional derivatives in a cone. -/
theorem derivative_bound {W : Set X} {x v : X} {t M δ A B : ℝ}
    (hs : ∀ y ∈ W, ContDiffAt ℝ ∞ g y)
    (hA : ∀ y ∈ W, ‖g y‖ ≤ A) (hB : ∀ y ∈ W, ‖fderiv ℝ (fderiv ℝ g) y‖ ≤ B)
    (hA₀ : 0 ≤ A) (hB₀ : 0 ≤ B) (ht : 0 < t) (hδ : 0 < δ) (hv : ‖v‖ ≤ M)
    (hseg : ∀ w : X, ‖w‖ ≤ δ → segment ℝ x (x + t • (v + w)) ⊆ W) :
    ‖fderiv ℝ g x‖ ≤ (2 * A / t + B * (M + δ) ^ 2 * t) * 2 / δ := by
  have hd : ∀ w : X, ‖w‖ ≤ δ →
      ‖fderiv ℝ g x (v + w)‖ ≤ 2 * A / t + B * (M + δ) ^ 2 * t :=
    fun w hw => directional_bound hs hA hB hB₀ ht
      ((norm_add_le _ _).trans (add_le_add hv hw)) (hseg w hw)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun z hz => ?_
  have h1 := hd (δ • z) (by rw [norm_smul, hz, mul_one, Real.norm_eq_abs, abs_of_pos hδ])
  have h0 := hd 0 (by rw [norm_zero]; exact hδ.le)
  have h2 := (norm_sub_le _ _).trans (add_le_add h1 h0)
  rw [add_zero, ← map_sub, add_sub_cancel_left, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hδ] at h2
  rw [le_div_iff₀ hδ]
  linarith only [h2]

end

variable {ι : Type}

/-- Uniform estimate for a family on small slabs with exponent `a`. -/
def Bound (D : ℝ → Set X) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : ι → X → E) : Prop :=
  ∃ L ≥ 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, ∀ y ∈ D τ, ‖g q y‖ ≤ L * F τ ^ a

/-- The family estimate up to any positive loss of exponent. -/
def Order (D : ℝ → Set X) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : ι → X → E) : Prop :=
  ∀ b : ℝ, 0 < b → b < a → Bound D F b g

/-- A family smooth on small slabs, with each derivative uniformly bounded on
small slabs. -/
def Smooth (D : ℝ → Set X) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ι → X → E) : Prop :=
  (∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, ∀ y ∈ D τ, ContDiffAt ℝ ∞ (g q) y) ∧
    ∀ j : ℕ, ∃ C : ℝ, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, ∀ y ∈ D τ,
      ‖iteratedFDeriv ℝ j (g q) y‖ ≤ C

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → X → E}

theorem Smooth.fderiv (h : Smooth D g) : Smooth D (fun q => fderiv ℝ (g q)) := by
  refine ⟨h.1.mono fun _ he q y hy => (he q y hy).fderiv_right (by simp), fun j => ?_⟩
  obtain ⟨C, hC⟩ := h.2 (j + 1)
  refine ⟨C, ?_⟩
  filter_upwards [hC] with τ hτ q y hy
  rw [norm_iteratedFDeriv_fderiv]
  exact hτ q y hy

theorem Smooth.bound_zero (F : ℝ → ℝ) (h : Smooth D g) :
    Bound D F 0 g := by
  obtain ⟨C, hC⟩ := h.2 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hC] with τ hτ q y hy
  rw [Real.rpow_zero, mul_one]
  have := hτ q y hy
  rw [norm_iteratedFDeriv_zero] at this
  exact this.trans (le_max_left _ _)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem Bound.weaken {F : ℝ → ℝ} {a b : ℝ} (h : Bound D F a g) (hf : Rapid F) (hb : 0 ≤ b)
    (hab : b ≤ a) : Bound D F b g := by
  obtain ⟨L, hL, h⟩ := h
  refine ⟨L, hL, ?_⟩
  filter_upwards [h, hf.le_one, hf.nonneg] with τ he hτ h0
  exact fun q x hx => (he q _ hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge' h0 hτ hb hab) hL)

/-- The same difference quotient works even when the amplitude vanishes.
In this case let the positive step tend to zero inside the cone. -/
theorem interpolate (hc : Cone D) (hf : Rapid F) (hg : Smooth D g)
    (hb : 0 < b) (hab : b < a) (hbc : 2*b ≤ a+c)
    (h₁ : Bound D F a g) (h₂ : Bound D F c (fun q => fderiv ℝ (fderiv ℝ (g q)))) :
    Bound D F b (fun q => fderiv ℝ (g q)) := by
  obtain ⟨M, hM, δ, hδ, hcone⟩ := hc
  obtain ⟨A, hA, ha⟩ := h₁
  obtain ⟨B, hB, hB'⟩ := h₂
  refine ⟨(2*A + B*(M+δ)^2)*2/δ, by positivity, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hcone, ha, hB', hf.mesh (sub_pos.mpr hab), hf.le_one, hf.nonneg, hg.1]
    with ε (hε : 0 < ε) hcone' ha' hb' hmesh hle hF hs
  intro q x hx
  obtain ⟨v, hv, hdir⟩ := hcone' x hx
  have haux : ∀ t ∈ Ioc 0 (ε/4), ‖fderiv ℝ (g q) x‖ ≤
      (2*(A * F ε ^ a)/t + (B * F ε ^ c)*(M+δ)^2*t)*2/δ :=
    fun t ht => derivative_bound (hs q) (ha' q) (hb' q)
      (by positivity) (by positivity) ht.1 hδ hv fun w hw => hdir w hw t ⟨ht.1.le, ht.2⟩
  rcases hF.eq_or_lt with hz | hp
  · rw [← hz, Real.zero_rpow hb.ne', mul_zero]
    have ha0 := (hb.trans hab).ne'
    have hlim : Tendsto (fun t : ℝ => ((B * F ε ^ c)*(M+δ)^2*t)*2/δ)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ht : ContinuousAt (fun t : ℝ => ((B * F ε ^ c)*(M+δ)^2*t)*2/δ) 0 := by fun_prop
      simpa [ContinuousWithinAt] using ht.continuousWithinAt (s := Ioi 0)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show 0 < ε/4 by positivity))] with t ht (ht' : t < ε/4)
    have he := haux t ⟨ht, ht'.le⟩
    rw [show F ε ^ a = 0 by rw [← hz, Real.zero_rpow ha0], mul_zero, mul_zero, zero_div,
      zero_add] at he
    exact he
  have hpow : F ε ^ a / F ε ^ (a-b) = F ε ^ b := by
    rw [← Real.rpow_sub hp, sub_sub_cancel]
  have hpow' : F ε ^ c * F ε ^ (a-b) ≤ F ε ^ b := by
    rw [← Real.rpow_add hp]
    exact Real.rpow_le_rpow_of_exponent_ge hp hle (by linarith)
  refine (haux _ ⟨Real.rpow_pos_of_pos hp _, hmesh⟩).trans ?_
  calc _ = (2*A*(F ε ^ a / F ε ^ (a-b)) + B*(M+δ)^2*(F ε ^ c * F ε ^ (a-b)))*2/δ := by ring
    _ ≤ (2*A*F ε ^ b + B*(M+δ)^2*F ε ^ b)*2/δ := by rw [hpow]; gcongr
    _ = _ := by ring

theorem exponent_step (n : ℕ) (ha : 0 < a) :
    2 * (a * ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) + 2)) ≤
      a + (a * n / (n + 2)) * n / (n + 2) := by
  push_cast
  field_simp
  linarith

theorem bootstrap (hc : Cone D) (hf : Rapid F) (n : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → X → E}
      {a : ℝ}, 0 ≤ a → Smooth D g → Bound D F a g →
        Bound D F (a * n / (n + 2)) (fun q => fderiv ℝ (g q)) := by
  induction n with
  | zero =>
    intro E _ _ g a _ hg _
    simp only [Nat.cast_zero, mul_zero, zero_div]
    exact hg.fderiv.bound_zero F
  | succ n ih =>
    intro E _ _ g a ha hg hb
    rcases ha.eq_or_lt with rfl | hp
    · rw [zero_mul, zero_div]
      exact hg.fderiv.bound_zero F
    have h1 := ih ha hg hb
    have h2 := ih (by positivity) hg.fderiv h1
    exact interpolate hc hf hg (by positivity)
      (by rw [div_lt_iff₀ (by positivity)]; linarith) (exponent_step n hp) hb h2

theorem fderiv_order (hc : Cone D) (hf : Rapid F) (hg : Smooth D g)
    (hg' : Order D F a g) : Order D F a (fun q => fderiv ℝ (g q)) := by
  intro b hb hba
  obtain ⟨c, hbc, hca⟩ := exists_between hba
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * b / (c - b))
  rw [div_lt_iff₀ (sub_pos.mpr hbc)] at hn
  have hpos := hb.trans hbc
  exact (bootstrap hc hf n hpos.le hg (hg' c hpos hca)).weaken hf hb.le (by
    rw [le_div_iff₀ (by positivity)]; linarith)

theorem jets (hc : Cone D) (hf : Rapid F) (j : ℕ) :
    ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ι → X → E},
      Smooth D g → Order D F a g → Order D F a (fun q => iteratedFDeriv ℝ j (g q)) := by
  induction j with
  | zero =>
    intro E _ _ g _ hg
    simpa only [Order, Bound, norm_iteratedFDeriv_zero] using hg
  | succ j ih =>
    intro E _ _ g hg hg'
    simpa only [Order, Bound, norm_iteratedFDeriv_fderiv] using
      ih hg.fderiv (fderiv_order hc hf hg hg')

theorem jets_upto (hf : Rapid F) (hbd : ∀ l : ℕ, Bound D F a (fun q => iteratedFDeriv ℝ l (g q)))
    (j : ℕ) : ∃ L ≥ 0, ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ q, ∀ y ∈ D τ, ∀ l ≤ j,
      ‖iteratedFDeriv ℝ l (g q) y‖ ≤ L * F τ ^ a := by
  induction j with
  | zero =>
    obtain ⟨L, hL, h⟩ := hbd 0
    refine ⟨L, hL, ?_⟩
    filter_upwards [h] with τ hτ q y hy l hl
    rw [Nat.le_zero.mp hl]
    exact hτ q y hy
  | succ j ih =>
    obtain ⟨L₁, hL₁, h₁⟩ := ih
    obtain ⟨L₂, hL₂, h₂⟩ := hbd (j + 1)
    refine ⟨max L₁ L₂, le_max_of_le_left hL₁, ?_⟩
    filter_upwards [h₁, h₂, hf.nonneg] with τ hτ₁ hτ₂ hF0 q y hy l hl
    have hF : 0 ≤ F τ ^ a := Real.rpow_nonneg hF0 a
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hl) with hlt | heq
    · exact (hτ₁ q y hy l (Nat.lt_succ_iff.mp hlt)).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hF)
    · subst heq
      exact (hτ₂ q y hy).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hF)

/-! Specialize a uniform estimate to a single function. Keeping the pointwise
form makes the constants easy to use in the slab and strip calculations. -/

namespace Single

def Bound (D : ℝ → Set X) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : X → E) : Prop :=
  ∃ L ≥ 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ x ∈ D ε, ‖g x‖ ≤ L * F ε ^ a

def Order (D : ℝ → Set X) (F : ℝ → ℝ) (a : ℝ) {E : Type} [NormedAddCommGroup E]
    (g : X → E) : Prop :=
  ∀ b : ℝ, 0 < b → b < a → Bound D F b g

variable {u : X → E}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem bound_iff : Bound D F a u ↔ JoinInterpolation.Bound D F a (fun _ : Unit => u) := by
  simp only [Bound, JoinInterpolation.Bound, forall_const]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℝ E] in
theorem order_iff : Order D F a u ↔ JoinInterpolation.Order D F a (fun _ : Unit => u) := by
  simp only [Order, JoinInterpolation.Order, bound_iff]

end Single
end QS.JoinInterpolation
