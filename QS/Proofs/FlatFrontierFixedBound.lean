module

public import QS.Proofs.FlatFrontierAnglePeriod
import Mathlib.Algebra.Field.Periodic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Uniform bounds for one mode on a meridian. A budget `P ψ K` says which real numbers
`K` are admissible at the current level. In `BodyEstimate` they are `A + F ψ ^ (2 - γ)`, for
arbitrary simultaneous bounds `A`. Passing to `loss P` divides the budget by the level. -/

@[expose] public section

namespace QS.FrontierStrip.SmoothPeriod

open Set FlatCollar
open scoped ContDiff

variable {ε L : ℝ} {f g : Plane → ℂ}

theorem const (a : ℂ) : SmoothPeriod ε L (fun _ => a) :=
  ⟨fun _ _ => contDiffAt_const, fun _ _ => rfl⟩

theorem mul (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    SmoothPeriod ε L (f * g) :=
  ⟨fun y h => (hf.smooth y h).mul (hg.smooth y h), fun y h => by
    simp only [Pi.mul_apply, hf.step y h, hg.step y h]⟩

theorem add (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    SmoothPeriod ε L (f + g) :=
  ⟨fun y h => (hf.smooth y h).add (hg.smooth y h), fun y h => by
    simp only [Pi.add_apply, hf.step y h, hg.step y h]⟩

theorem sub (hf : SmoothPeriod ε L f) (hg : SmoothPeriod ε L g) :
    SmoothPeriod ε L (f - g) :=
  ⟨fun y h => (hf.smooth y h).sub (hg.smooth y h), fun y h => by
    simp only [Pi.sub_apply, hf.step y h, hg.step y h]⟩

theorem neg (hf : SmoothPeriod ε L f) : SmoothPeriod ε L (-f) :=
  ⟨fun y h => (hf.smooth y h).neg, fun y h => by simp only [Pi.neg_apply, hf.step y h]⟩

theorem inv (hf : SmoothPeriod ε L f) (hne : ∀ y : Plane, y.1 ∈ Icc 0 ε → f y ≠ 0) :
    SmoothPeriod ε L f⁻¹ :=
  ⟨fun y h => (hf.smooth y h).inv (hne y h), fun y h => by
    simp only [Pi.inv_apply, hf.step y h]⟩

theorem complex {a : Plane → ℝ} (ha : SmoothPeriod ε L a) :
    SmoothPeriod ε L (fun y => (a y : ℂ)) :=
  ⟨fun y h => Complex.ofRealCLM.contDiff.contDiffAt.comp y (ha.smooth y h),
    fun y h => congrArg Complex.ofReal (ha.step y h)⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Plane → E}

theorem periodic (ha : SmoothPeriod ε L a) {ψ : ℝ} (h : ψ ∈ Icc 0 ε) :
    Function.Periodic (fun m => a (ψ,m)) L := by
  intro m
  simpa only [Prod.mk_add_mk, add_zero] using ha.step (ψ,m) h

theorem bound (ha : SmoothPeriod ε L a) (hL : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ ψ ∈ Icc 0 ε, ∀ m : ℝ, ‖a (ψ,m)‖ ≤ C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (f := a) (s := Icc 0 ε ×ˢ Icc 0 L) (fun y hy => (ha.smooth y hy.1).continuousAt.continuousWithinAt)
  refine ⟨max C 1, lt_of_lt_of_le one_pos (le_max_right _ _),fun ψ hψ m => ?_⟩
  obtain ⟨u,hu,he⟩ := (ha.periodic hψ).exists_mem_Ico₀ hL m
  rw [he]
  exact (hC (ψ,u) ⟨hψ,hu.1,hu.2.le⟩).trans (le_max_left _ _)

end QS.FrontierStrip.SmoothPeriod

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar

abbrev Field := Plane → ℂ
abbrev Budget := ℝ → ℝ → Prop

def loss (P : Budget) : Budget := fun ψ K => P ψ (ψ * K)

/-- Uniformly for every lifted meridional angle and admissible budget at each
sufficiently small positive level. The constant may depend on the frequency. -/
def Est (P : Budget) (f : Field) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → ∀ m : ℝ, ‖f (ψ,m)‖ ≤ C * K

namespace Est

variable {P R : Budget} {f g : Field} {ε L : ℝ}

theorem add (hf : Est P f) (hg : Est P g) : Est P (f + g) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨D,hD,hg⟩ := hg
  refine ⟨C+D,add_pos hC hD,?_⟩
  filter_upwards [hf,hg] with ψ h₁ h₂
  intro K hK m
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ K hK m) (h₂ K hK m))

theorem neg (hf : Est P f) : Est P (-f) := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf] with ψ h
  simpa only [Pi.neg_apply,norm_neg] using h

theorem sub (hf : Est P f) (hg : Est P g) : Est P (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

theorem scale (hf : Est P f)
    (hg : ∃ B : ℝ, 0 < B ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ m, ‖g (ψ,m)‖ ≤ B) :
    Est P (g * f) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [hf,hg] with ψ h₁ h₂
  intro K hK m
  rw [Pi.mul_apply,norm_mul,mul_assoc]
  exact mul_le_mul (h₂ _) (h₁ K hK m) (norm_nonneg _) hB.le

theorem mul (hf : Est P f) (hg : SmoothPeriod ε L g) (hε : 0 < ε) (hL : 0 < L) :
    Est P (g * f) := by
  obtain ⟨B,hB,hb⟩ := hg.bound hL
  exact hf.scale ⟨B,hB,Filter.eventually_of_mem (Ioc_mem_nhdsGT hε) fun ψ h => hb ψ ⟨h.1.le,h.2⟩⟩

theorem congr (hf : Est P f)
    (he : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → ∀ m, g (ψ,m) = f (ψ,m)) : Est P g := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,he] with ψ h₁ h₂
  intro K hK m
  rw [h₂ K hK m]
  exact h₁ K hK m

theorem replace (hf : Est P f)
    (he : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ m, g (ψ,m) = f (ψ,m)) : Est P g :=
  hf.congr (he.mono fun _ h _ _ => h)

theorem mono (hf : Est P f)
    (h : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, R ψ K → ∃ k ≤ K, P ψ k) : Est R f := by
  obtain ⟨C,hC,hf⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,h] with ψ h₁ h₂
  intro K hK m
  obtain ⟨k,hk,hpk⟩ := h₂ K hK
  exact (h₁ _ hpk m).trans (mul_le_mul_of_nonneg_left hk hC.le)

theorem lose (hf : Est P f) : Est (loss P) f := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,Ioc_mem_nhdsGT one_pos] with ψ h₁ hψ
  intro K hK m
  have ha := h₁ (ψ*K) hK m
  have hK0 : 0 ≤ K := nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_right ((norm_nonneg _).trans ha) hC) hψ.1
  exact ha.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hK0 hψ.2) hC.le)

theorem unloss (hf : Est (loss P) f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → ∀ m : ℝ,
      ‖f (ψ,m)‖ ≤ C * ψ⁻¹ * K := by
  obtain ⟨C,hC,h⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with ψ h₁ hψ
  intro K hK m
  rw [mul_assoc]
  exact h₁ _ (by simpa only [loss,mul_inv_cancel_left₀ (ne_of_gt hψ)] using hK) m

end Est
end QS.FlatFixed
