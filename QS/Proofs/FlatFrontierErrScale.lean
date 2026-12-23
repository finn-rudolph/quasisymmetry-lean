module

public import QS.Proofs.FlatFrontierLocalError
import QS.Proofs.FlatFrontierEstimatesRules
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Rules for coefficient multiplication, frequency weights and derivatives of the local errors. -/

public section

namespace QS.FrontierRows.Err

open Set Filter Topology FlatCollar FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} {Ω : Zone} {k : ℝ} {f g : Family} {ε : ℝ}
    (hf : Err d Ω k f)

include hf

theorem scalar {c : ℝ → ℤ → ℂ} {b : ℕ} (hc : ∀ r n, n ≠ 0 → ‖c r n‖ ≤ |(n:ℝ)|^b) :
    Err d Ω k (fun r n y => c r n * f r n y) := by
  refine ⟨?_,fun a j γ hγ => ?_⟩
  · filter_upwards [hf.smooth] with τ hs r n hn y hy hx
    exact contDiffAt_const.mul (hs r n hn y hy hx)
  obtain ⟨C,hC,hb⟩ := hf.bound (a+b) j γ hγ
  refine ⟨C,hC,?_⟩
  filter_upwards [hb,hf.smooth] with τ hu hs r n hn y hy hx i h
  change _ * ‖iteratedFDeriv ℝ i (fun z => c r n • f r n z) y‖ ≤ _
  rw [norm_const_smul (hs _ _ hn _ hy hx),← mul_assoc]
  refine le_trans ?_ (hu _ _ hn _ hy hx i h)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc r n hn) (by positivity))
    (norm_nonneg _)

theorem neg : Err d Ω k (fun r n y => -f r n y) := by
  simpa using hf.scalar (b := 0) (c := fun _ _ => -1) (by simp)

theorem sub (hg : Err d Ω k g) : Err d Ω k (fun r n y => f r n y - g r n y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem coeff (hs : NearOn Ω fun _ r n y => ContDiffAt ℝ ∞ (g r n) y)
    (hb : ∀ j : ℕ, ∃ K : ℝ, 0 < K ∧ NearOn Ω fun _ r n y =>
      ∀ i ≤ j, ‖iteratedFDeriv ℝ i (g r n) y‖ ≤ K) :
    Err d Ω k (fun r n y => g r n y * f r n y) := by
  refine ⟨?_,fun a j γ hγ => ?_⟩
  · filter_upwards [hf.smooth,hs] with τ ht hs r n hn y hy hx
    exact (hs r n hn y hy hx).mul (ht r n hn y hy hx)
  obtain ⟨C,hC,hb'⟩ := hf.bound a j γ hγ
  obtain ⟨K,hK,hu⟩ := hb j
  refine ⟨2^j*(K*C),by positivity,?_⟩
  filter_upwards [hb',hu,hf.smooth,hs] with τ ht hb hs' hv r n hn y hy hx i hi
  have hn' := pow_pos (abs_pos.mpr (Int.cast_ne_zero.mpr hn : (n:ℝ) ≠ 0)) a
  have hi' (l) (hl : l ≤ i) : ‖iteratedFDeriv ℝ l (f r n) y‖ ≤
      (C * d.F τ ^ (k-γ)) / |(n:ℝ)|^a := by
    rw [le_div_iff₀ hn',mul_comm]
    exact ht _ _ hn _ hy hx l (hl.trans hi)
  have he := norm_iteratedFDeriv_mul_le_of_bounds i (hv _ _ hn _ hy hx) (hs' _ _ hn _ hy hx)
    (fun l hl => hb r n hn y hy hx l (hl.trans hi)) hi'
  have hu' := (norm_nonneg _).trans (hi' 0 (Nat.zero_le i))
  refine (mul_le_mul_of_nonneg_left he hn'.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (mul_nonneg hK.le hu')) hn'.le).trans ?_
  exact le_of_eq (by field_simp)

theorem symbol {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {K : Set P}
    {a : P × Plane → ℂ} (he : 0 < ε) (hl : 0 < d.L) (hk : IsCompact K)
    (ha : Symbol ε d.L K a) {p : ℝ → ℤ → P} (hp : ∀ r n, n ≠ 0 → p r n ∈ K) :
    Err d Ω k (fun r n y => a (p r n,y) * f r n y) := by
  apply hf.coeff (g := fun r n y => a (p r n,y))
  · filter_upwards [Ioc_mem_nhdsGT he] with τ hτ r n hn y _ hy
    exact ha.slice (hp _ _ hn) ⟨hy.1,hy.2.trans hτ.2⟩
  intro j
  obtain ⟨C,hC⟩ := family_periodic he hl hk ha.smooth ha.step j
  refine ⟨max 1 C,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT he] with τ hτ r n hn y _ hy i hi
  exact (hC _ (hp _ _ hn) y ⟨hy.1,hy.2.trans hτ.2⟩ _ hi).trans (le_max_right _ _)

theorem period {a : FlatFixed.Field} (he : 0 < ε) (hl : 0 < d.L) (ha : SmoothPeriod ε d.L a) :
    Err d Ω k (fun r n y => a y * f r n y) :=
  hf.symbol he hl (show IsCompact ({(0:ℝ)} : Set ℝ) from isCompact_singleton)
    (Symbol.field ha) (p := fun _ _ => (0:ℝ)) (fun _ _ _ => rfl)

theorem diff (w : Plane) :
    Err d Ω k (fun r n y => fderiv ℝ (f r n) y w) := by
  refine ⟨?_,fun a j γ hγ => ?_⟩
  · filter_upwards [hf.smooth] with τ ht r n hn y hy hx
    exact contDiffAt_fderiv_apply w (ht _ _ hn _ hy hx)
  obtain ⟨C,hC,hb⟩ := hf.bound a (j+1) γ hγ
  refine ⟨(‖w‖+1)*C,by positivity,?_⟩
  filter_upwards [hb,hf.smooth] with τ hu hs r n hn y hy hx i hi
  have he := norm_iteratedFDeriv_fderiv_apply_le i w (hs r n hn y hy hx)
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [mul_left_comm, mul_assoc (‖w‖+1)]
  exact mul_le_mul (by linarith) (hu _ _ hn _ hy hx _ (Nat.succ_le_succ hi))
    (by positivity) (by positivity)

theorem m : Err d Ω k (fun r n => dm (f r n)) := by
  apply (hf.diff (0,1)).congr
  filter_upwards [hf.smooth] with τ ht r n hn y hy hx
  filter_upwards [(contDiffAt_infty.mp (ht r n hn y hy hx) 1).eventually (by simp)] with z hz
  exact dm_eq (hz.differentiableAt (by simp))

theorem x : Err d Ω k (fun r n => chartX (f r n)) := by
  apply (hf.diff (1,0)).congr
  filter_upwards [hf.smooth] with τ ht r n hn y hy hx
  filter_upwards [(contDiffAt_infty.mp (ht r n hn y hy hx) 1).eventually (by simp)] with z hz
  exact chartX_eq (hz.differentiableAt (by simp))

end QS.FrontierRows.Err
