module

public import QS.Proofs.CoreZeroGainStep
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Start the orbit iteration with a qualitative comparison at degree
four. An upper bound for degree seventeen is unnecessary. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Filter Topology Asymptotics

noncomputable section

abbrev Seq := ℕ → ℝ

/-- Degrees five through seventeen. The last degree supplies only
the rows with no additional derivative. -/
structure Ladder (M : ℕ → Seq) (V : ℕ → ℕ → Level) (a k : Seq) (C : ℝ) : Prop where
  pos : 0 < C
  mass : ∀ j i, 0 ≤ M j i
  mono : ∀ j l, j ≤ l → ∀ i, M j i ≤ M l i
  shear : ∀ i, 0 ≤ a i
  real : ∀ i, 0 ≤ k i
  small : Tendsto (a+k) atTop (𝓝 0)
  estimates : ∀ j, 5 ≤ j → j ≤ 17 → ∀ᶠ i in atTop,
    (V j i).Bounds C (a i) (k i) (M (j-1) i) (M j i)
  next : ∀ j, 5 ≤ j → j ≤ 16 → ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
    (V j i).Next (V (j+1) i) C (a i) (k i) (M (j-1) i) (M j i) (M (j+1) i) ε

namespace Ladder

open Level

variable {M : ℕ → Seq} {V : ℕ → ℕ → Level} {a k : Seq} {C : ℝ}
    (p : Ladder M V a k C)

include p

theorem both (j : ℕ) (lo : 5 ≤ j) (hi : j ≤ 16) :
    ∀ᶠ i in atTop,
      M j i ≤ 2*stepCost C*(M (j-1) i + (V j i).H) ∧
      M j i ≤ 2*stepCost C*(M (j-1) i + a i^2*M (j+1) i) := by
  have dp := stepCost_pos p.pos
  let ε := min 1 (1/(2*stepCost C))
  have pe : 0 < ε := lt_min zero_lt_one (by positivity)
  have tiny : 2*(stepCost C*ε) ≤ 1 := by
    have h : ε ≤ 1/(2*stepCost C) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*stepCost C)).mp h]
  have l : Tendsto (fun i => 2*(factor C*(a i+k i)*C)) atTop (𝓝 0) := by
    simpa only [Pi.add_def,mul_zero,zero_mul] using
      ((p.small.const_mul (factor C)).mul_const C).const_mul 2
  filter_upwards [p.estimates j lo (by omega), p.estimates (j+1) (by omega) (by omega),
    p.next j lo hi ε pe, p.small.eventually (gt_mem_nhds pe),
    l.eventually (gt_mem_nhds zero_lt_one)] with i h u t s d
  rw [Nat.add_sub_cancel] at u
  exact t.both h u p.pos (p.shear i) (p.real i) (p.mass _ _) (p.mass _ _)
    (p.mass _ _) (le_of_lt s) (min_le_left _ _) d.le tiny

theorem low (seed : M 4 =o[atTop] M 14) {j n : ℕ} (ln : 14 ≤ n) (hn : n ≤ 16)
    (lo : 4 ≤ j) (hi : j < n) : M j =o[atTop] M n := by
  induction j, lo using Nat.le_induction with
  | base =>
    apply seed.trans_isBigO (IsBigO.of_bound' (Eventually.of_forall fun i => ?_))
    rw [Real.norm_of_nonneg (p.mass _ _),Real.norm_of_nonneg (p.mass _ _)]
    exact p.mono 14 n ln i
  | succ j lo ih =>
    have h := ih (by omega)
    have y : Tendsto a atTop (𝓝 0) := by
      apply squeeze_zero p.shear (fun i => le_add_of_nonneg_right (p.real i)) p.small
    have a2 : Tendsto (fun i => a i^2) atTop (𝓝 0) := by simpa using y.pow 2
    apply IsLittleO.of_bound
    intro δ d
    have cp := stepCost_pos p.pos
    have e : 0 < δ/(4*stepCost C) := by positivity
    filter_upwards [p.both (j+1) (by omega) (by omega),h.bound e,
      a2.eventually (gt_mem_nhds e)] with i b ih' l
    simp only [Real.norm_of_nonneg (p.mass _ _)] at ih' ⊢
    have m := b.2
    rw [Nat.add_sub_cancel] at m
    have q := mul_le_mul (le_of_lt l) (p.mono (j+1+1) n (by omega) i) (p.mass _ _) e.le
    calc
      _ ≤ _ := m
      _ ≤ 2*stepCost C*(δ/(4*stepCost C)*M n i + δ/(4*stepCost C)*M n i) :=
        mul_le_mul_of_nonneg_left (add_le_add ih' q) (by positivity)
      _ = _ := by field_simp; ring

theorem drop (base : M 4 =o[atTop] M 14) (j : ℕ) (lo : 14 ≤ j) (hi : j ≤ 16) :
    ∀ᶠ i in atTop, M j i ≤ 4*stepCost C*(V j i).H ∧
      M j i ≤ 4*stepCost C*M (j+1) i*a i^2 := by
  have cp := stepCost_pos p.pos
  have e : 0 < 1/(4*stepCost C) := by positivity
  filter_upwards [p.both j (by omega) hi,(p.low base lo hi (j := j-1) (by omega) (by omega)).bound e] with i b h
  rw [Real.norm_of_nonneg (p.mass _ _),Real.norm_of_nonneg (p.mass _ _),
    div_mul_eq_mul_div,one_mul] at h
  have k := (le_div_iff₀ (by positivity : 0 < 4*stepCost C)).mp h
  constructor <;> linarith only [k,b.1,b.2]

end Ladder
end
end QS.CoreZero.Orbit
