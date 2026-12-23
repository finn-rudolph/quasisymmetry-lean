module

public import QS.Proofs.FlatFrontierFixedDegree
public import QS.Proofs.FlatFrontierFixedConstraint
import Mathlib.Tactic.Ring

/-! The bound for the differentiated constraint. Write b for the slope norm, S for |σ| and K for
the datum divided by ψ. On b²ψ ≥ 1 the order-three allowance b²(K+bS) covers a second loss of
ψ⁻¹. Multiplication by a coefficient of degree i spends i orders. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

structure Slopes where
  d : FlatCollar
  ε : ℝ
  k : ℤ × ℤ
  P : Budget
  σ : Field

namespace Slopes

variable {b : Slopes} {ψ K r : ℝ}

structure Large (b : Slopes) (ψ K r : ℝ) : Prop where
  cost : loss b.P ψ K
  nonneg : 0 ≤ K
  steep : 1 ≤ slopeNorm r ^ 2 * ψ
  component : ∃ J, b.d.IsSlopeComponent b.ε b.k J r ∧ ψ ∈ J

theorem Large.active (h : b.Large ψ K r) : ψ ∈ b.d.active ∩ Ioo 0 b.ε := by
  obtain ⟨J,H,hJ⟩ := h.component
  exact H.sub hJ

noncomputable def price (b : Slopes) (ψ K r : ℝ) : ℝ := K / slopeNorm r + ‖b.σ (ψ,0)‖

theorem Large.price_nonneg (h : b.Large ψ K r) : 0 ≤ b.price ψ K r :=
  add_nonneg (div_nonneg h.nonneg (slopeNorm_pos r).le) (norm_nonneg _)

theorem Large.first (_h : b.Large ψ K r) : K ≤ slopeNorm r * b.price ψ K r := by
  rw [price,mul_add,mul_div_cancel₀ _ (slopeNorm_pos r).ne']
  exact le_add_of_nonneg_right (mul_nonneg (slopeNorm_pos r).le (norm_nonneg _))

theorem Large.second (h : b.Large ψ K r) : K / ψ ≤ slopeNorm r ^ 3 * b.price ψ K r := by
  calc
    _ ≤ slopeNorm r ^ 2 * K := by
      rw [div_le_iff₀ h.active.2.1,mul_right_comm]
      exact le_mul_of_one_le_left h.nonneg h.steep
    _ ≤ slopeNorm r ^ 2 * (slopeNorm r * b.price ψ K r) :=
      mul_le_mul_of_nonneg_left h.first (sq_nonneg _)
    _ = _ := by ring

def budget (b : Slopes) : Budget :=
  fun ψ W => ∃ K r, b.Large ψ K r ∧ W = slopeNorm r ^ 3 * b.price ψ K r

theorem budget_est (b : Slopes) {f : Field}
    (h : Est (loss (loss (cut b.P b.d.active))) f) : Est b.budget f := by
  apply h.mono
  filter_upwards with ψ
  rintro _ ⟨K,r,h,rfl⟩
  refine ⟨K / ψ,h.second,?_⟩
  simp only [loss,mul_div_cancel₀ _ h.active.2.1.ne']
  exact ⟨h.cost,h.active.1⟩

theorem accept (b : Slopes) (hε : 0 < b.ε) (hL : 0 < b.d.L) :
    Accepts b.ε b.d.L (cut b.P b.d.active) (Basic b.ε b.d.L b.budget) :=
  allows hε hL (fun h => b.budget_est h.lose.lose)

theorem control (b : Slopes) {w : Fields} {c f g : Field}
    {H : System b.ε b.d.L b.P b.d.active w} (S : Sharp H c f g) :
    Controlled w (Basic b.ε b.d.L b.budget) := by
  have aux {a : Field} (h : Basic b.ε b.d.L (loss b.P) a) :
      Basic b.ε b.d.L b.budget a :=
    ⟨h.1,b.budget_est (h.2.lose.cut b.d.active)⟩
  exact ⟨aux ⟨H.y.1,H.y.2.lose⟩,aux ⟨H.d.1,H.d.2.lose⟩,aux H.v,aux H.source.1,
    aux H.xy.1,aux H.xd',⟨xd.regular H.width H.u,b.budget_est (H.xu.cut _)⟩,
    xd.regular H.width H.h,b.budget_est S.pressureX⟩

end Slopes

def Size (b : Slopes) (i : ℕ) (f : Family) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K r, b.Large ψ K r → ∀ m : ℝ,
    ‖f r (ψ,m)‖ ≤ C * (slopeNorm r ^ i * b.price ψ K r)

namespace Size

variable {b : Slopes} {i j : ℕ} {a : Field} {f g : Family}

theorem first (b : Slopes) (h : Est (loss b.P) a) : Size b 1 (fun _ => a) := by
  obtain ⟨C,hC,H⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with ψ h
  intro K r hK m
  rw [pow_one]
  exact (h K hK.cost m).trans (mul_le_mul_of_nonneg_left hK.first hC.le)

theorem est (ha : Size b 3 (fun _ => a)) : Est b.budget a := by
  obtain ⟨C,hC,H⟩ := ha
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with ψ h
  rintro _ ⟨K,r,hK,rfl⟩ m
  exact h K r hK m

theorem of_est (b : Slopes) (ha : Est b.budget a) : Size b 3 (fun _ => a) := by
  obtain ⟨C,hC,H⟩ := ha
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with ψ h
  exact fun K r hK => h _ ⟨K,r,hK,rfl⟩

theorem replace (hf : Size b i f)
    (he : ∀ ψ K r, b.Large ψ K r → ∀ m, g r (ψ,m) = f r (ψ,m)) : Size b i g := by
  obtain ⟨C,hC,H⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with ψ h
  intro K r hK m
  rw [he ψ K r hK m]
  exact h K r hK m

theorem increase (hf : Size b i f) (h : i ≤ j) : Size b j f := by
  obtain ⟨C,hC,H⟩ := hf
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with ψ hh
  intro K r hK m
  exact (hh K r hK m).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (slopeNorm_one_le r) h) hK.price_nonneg) hC.le)

theorem add (hf : Size b i f) (hg : Size b i g) :
    Size b i (fun r => f r + g r) := by
  obtain ⟨C,hC,H⟩ := hf
  obtain ⟨B,hB,G⟩ := hg
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [H,G] with ψ h g'
  intro K r hK m
  rw [Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h K r hK m) (g' K r hK m))

theorem sub (hf : Size b i f) (hg : Size b i g) :
    Size b i (fun r => f r - g r) := by
  obtain ⟨C,hC,H⟩ := hf
  obtain ⟨B,hB,G⟩ := hg
  refine ⟨C+B,add_pos hC hB,?_⟩
  filter_upwards [H,G] with ψ h g'
  intro K r hK m
  rw [Pi.sub_apply,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h K r hK m) (g' K r hK m))

theorem mul (hf : Size b i f) (hg : Degree b.ε b.d.L j g) :
    Size b (j+i) (fun r => g r * f r) := by
  obtain ⟨C,hC,H⟩ := hf
  obtain ⟨B,hB,G⟩ := hg.bound
  refine ⟨B*C,mul_pos hB hC,?_⟩
  filter_upwards [H] with ψ h
  intro K r hK m
  have he := G r (ψ,m) hK.active.2
  rw [Pi.mul_apply,norm_mul]
  refine (mul_le_mul he (h K r hK m) (norm_nonneg _) ((norm_nonneg _).trans he)).trans ?_
  rw [pow_add]
  exact le_of_eq (by ring)

end Size
end QS.FlatFixed
