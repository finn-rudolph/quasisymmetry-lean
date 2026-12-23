module

public import QS.Lib.ClockOrdinaryPoleGap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Lift the normalized functions in the *same* local coordinate.
If a remainder is too large, one of minimal order supplies the scale
for a fractional variation. No completeness or discrete value group
assumption is needed. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole.Series

open ActiveClock TaylorField IntermediateField

noncomputable section

def Fits {u : Curve} {w : Place} (_h : OrdinaryPole u w) (m : ℕ) (x : Ser) (p : Polynomial ℂ) :=
  w.small ((x-ev u p) / q u^m)

variable {u : Curve} {w : Place} (g : OrdinaryPole u w) {ι : Type} [Fintype ι]

theorem lift {d : ℕ} {x : ι → Ser} {a : ι → ℂ}
    (halg : ∀ i, x i ∈ u.E) (hc : ∀ i, w.small (x i - c (a i)))
    (hkill : ∀ (f : Gap u w), f.m < d → ∀ (b : ι → ℂ), (∀ i, f.Has (x i) (a i) (b i)) → ∀ i, b i = 0)
    (m : ℕ) (hm : m ≤ d) : ∃ p : ι → Polynomial ℂ, (∀ i, Fits g m (x i) (p i)) ∧
      ∀ i, (p i).natDegree ≤ m := by
  classical
  induction m with
  | zero =>
    exact ⟨fun i => Polynomial.C (a i),fun i => by simpa [Fits,ev_C] using hc i,
      fun i => by simp⟩
  | succ m ih =>
    obtain ⟨p,hp,hnat⟩ := ih (by omega)
    let y := fun i => x i-ev u (p i)
    have hy (i) : y i ∈ u.E := sub_mem (halg i) (ev_mem _)
    have hn := pow_ne_zero (m+1) (q_ne u)
    have he (i) : y i / q u^(m+1) ∈ w.reg := by
      by_contra hb
      have hi : y i ≠ 0 := by
        intro hz
        exact hb (by rw [hz,zero_div]; exact w.reg.zero_mem)
      let s := Finset.univ.filter (fun j => y j ≠ 0)
      have hs : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image s (fun j => w.o (y j)) ⟨i,hs⟩
      have hj' := (Finset.mem_filter.mp hj).2
      have hl : w.small (q u^(m+1)/y j) := by
        have hne : ¬ (0 ≤ w.o (y i / q u^(m+1))) := fun h => hb (Or.inr h)
        rw [w.law.div hi hn] at hne
        right
        rw [w.law.div hn hj']
        linarith [hmin i hs]
      let f : Gap u w := ⟨g,m,y j,hy j,hj',hp j,hl⟩
      have hh (k) : y k / y j ∈ w.reg := by
        by_cases hk : y k = 0
        · rw [hk,zero_div]; exact w.reg.zero_mem
        right
        rw [w.law.div hk hj']
        exact sub_nonneg.mpr (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩))
      choose b h using fun k => g.value (div_mem (hy k) (hy j)) (hh k)
      have hz := hkill f hm b (fun k => ⟨hc k,p k,h k⟩) j
      have hj₀ := h j
      rw [Ramification.Near,hz,map_zero,sub_zero,div_self hj',← map_one c] at hj₀
      exact one_ne_zero hj₀.const_zero
    choose b h using fun i => g.value (div_mem (hy i) (pow_mem (q_mem _) _)) (he i)
    refine ⟨fun i => p i + Polynomial.C (b i)*Polynomial.X^(m+1),?_,?_⟩
    case refine_2 =>
      intro i
      apply Polynomial.natDegree_add_le _ _ |>.trans
      refine max_le (Nat.le_succ_of_le (hnat i)) ((Polynomial.natDegree_C_mul_le _ _).trans ?_)
      rw [Polynomial.natDegree_X_pow]
    intro i
    unfold Fits
    unfold Ramification.Near at h
    convert h i using 1
    rw [map_add,map_mul,map_pow,ev_X,ev_C]
    unfold y
    field_simp
    ring

end

end QS.ClockCurve.Curve.OrdinaryPole.Series
