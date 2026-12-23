module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.Choose
import Mathlib.Data.Nat.Cast.Basic

/-! The scalar recursion at a fixed positive H degree a. Use derivatives at ℓ = 0 for logarithmic
coefficients. Start at any common Laurent lower bound q and index exponents by q + m/b. Here ρ
m = q + m/b + aR, and A k is a times the coefficient of A₀ at exponent k/b for k > 0. Only one
ρ m can vanish. Forward substitution in m avoids an integrating factor and costs at most one
extra log degree. -/

@[expose] public section

namespace QS.ClockExclusion.LogLift

noncomputable section

variable {K : Type*} [Field K]

def Cut (d : ℕ) (x : ℕ → K) := ∀ i ≥ d, x i = 0

/-- At a nonresonant exponent, solve downwards starting with zero tail. -/
theorem regular {r : K} (hr : r ≠ 0) {d : ℕ} {w : ℕ → K} (hw : Cut d w) :
    ∃ x, Cut d x ∧ ∀ i, r*x i+x (i+1) = w i := by
  induction d generalizing w with
  | zero =>
    exact ⟨fun _ => 0,fun _ _ => rfl,fun i => by rw [hw i (Nat.zero_le _),mul_zero,add_zero]⟩
  | succ d ih =>
    obtain ⟨y,hy,he⟩ := ih (w := fun i => w (i+1)) (fun i hi => hw _ (by omega))
    refine ⟨fun | 0 => (w 0-y 0)/r | i+1 => y i,?_,?_⟩
    · rintro (_|i) hi
      · omega
      exact hy i (by omega)
    rintro (_|i)
    · change r*((w 0-y 0)/r)+y 0 = w 0
      rw [mul_div_cancel₀ _ hr,sub_add_cancel]
    exact he i

/-- The diagonal may cross zero once. Accumulate lower positive t
powers only, keeping the input's lower Laurent bound. -/
theorem solve (ρ A : ℕ → K) (hρ : Function.Injective ρ)
    (w : ℕ → ℕ → K) (d : ℕ) (hw : ∀ m, Cut d (w m)) :
    ∃ x : ℕ → ℕ → K, (∀ m, Cut (d+1) (x m)) ∧ ∀ m i,
      ρ m*x m i+x m (i+1) + ∑ k ∈ Finset.range m, A (m-k)*x k i = w m i := by
  classical
  let bound (m : ℕ) := if ∃ k < m, ρ k = 0 then d+1 else d
  have monotone : Monotone bound := by
    intro m n h
    unfold bound
    split_ifs with a b b
    · exact le_rfl
    · obtain ⟨k,hk,hz⟩ := a
      exact (b ⟨k,hk.trans_le h,hz⟩).elim
    · omega
    exact le_rfl
  have step (m : ℕ) (x : ℕ → ℕ → K) (hx : ∀ k < m, Cut (bound (k+1)) (x k)) :
      ∃ y, Cut (bound (m+1)) y ∧ ∀ i, ρ m*y i+y (i+1) +
        ∑ k ∈ Finset.range m, A (m-k)*x k i = w m i := by
    let rhs (i : ℕ) := w m i - ∑ k ∈ Finset.range m, A (m-k)*x k i
    have hb : Cut (bound m) rhs := by
      intro i hi
      have hd : d ≤ bound m := by unfold bound; split <;> omega
      unfold rhs
      rw [hw m i (hd.trans hi),Finset.sum_eq_zero,sub_zero]
      intro k hk
      have lt := Finset.mem_range.mp hk
      rw [hx k lt i ((monotone lt).trans hi),mul_zero]
    by_cases hz : ρ m = 0
    · have h₀ : ¬∃ k < m, ρ k = 0 := by
        rintro ⟨k,hk,he⟩
        exact hk.ne (hρ (he.trans hz.symm))
      have h₁ : ∃ k < m+1, ρ k = 0 := ⟨m,Nat.lt_succ_self m,hz⟩
      rw [show bound m = d from ite_eq_right h₀] at hb
      rw [show bound (m+1) = d+1 from ite_eq_left h₁]
      refine ⟨fun | 0 => 0 | i+1 => rhs i,?_,?_⟩
      · rintro (_|i) hi
        · rfl
        exact hb i (by omega)
      intro i
      rw [hz,zero_mul,zero_add]
      exact sub_add_cancel _ _
    obtain ⟨y,hy,he⟩ := regular hz hb
    refine ⟨y,fun i hi => hy i ((monotone (Nat.le_succ m)).trans hi),fun i => ?_⟩
    exact (eq_sub_iff_add_eq.mp (he i))
  choose! nextRow hn using step
  let advance (m : ℕ) (p : ∀ k, k < m → ℕ → K) :=
    nextRow m (fun k => if h : k < m then p k h else 0)
  let x (m : ℕ) : ℕ → K := Nat.strongRecOn m advance
  have calcRow (m : ℕ) : Cut (bound (m+1)) (x m) ∧ ∀ i, ρ m*x m i+x m (i+1) +
      ∑ k ∈ Finset.range m, A (m-k)*x k i = w m i := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      let p (k : ℕ) := if k < m then x k else 0
      have hp (k : ℕ) (hk : k < m) : p k = x k := ite_eq_left hk
      have he : x m = nextRow m p := Nat.strongRecOn_eq advance m
      have hs := hn m p (fun k hk => by rw [hp k hk]; exact (ih k hk).1)
      rw [← he] at hs
      refine ⟨hs.1,fun i => ?_⟩
      rw [← hs.2 i]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [hp k (Finset.mem_range.mp hk)]
  refine ⟨x,fun m i hi => (calcRow m).1 i ?_,fun m => (calcRow m).2⟩
  unfold bound
  split <;> omega

/-- Laurent lattice q + m/b. A k for k > 0 is the coefficient of a A₀.
There is no uniformity requirement on q, b or d across H degrees. -/
theorem lattice [CharZero K] (q a R b : K) (hb : b ≠ 0) (A : ℕ → K)
    (w : ℕ → ℕ → K) (d : ℕ) (hw : ∀ m, Cut d (w m)) :
    ∃ x : ℕ → ℕ → K, (∀ m, Cut (d+1) (x m)) ∧ ∀ m i : ℕ,
      (q+(m:K)/b+a*R)*x m i+x m (i+1) +
        ∑ k ∈ Finset.range m, A (m-k)*x k i = w m i := by
  refine solve (fun m : ℕ => q+(m:K)/b+a*R) A ?_ w d hw
  intro i j h
  have he : (i:K)/b = (j:K)/b := add_left_cancel (add_right_cancel h)
  exact Nat.cast_injective (by simpa only [div_mul_cancel₀ _ hb] using congrArg (· * b) he)

end
end QS.ClockExclusion.LogLift
