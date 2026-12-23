module

public import QS.Lib.IndependentClockDimensionGeneric
import Mathlib.Tactic.Linarith

/-! Choose a weight-one scale by the moving-direction test. A unique
coordinate of largest weight is impossible, in particular H alone. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.LogOrder MomentField IntermediateField Polynomial

variable {K : Type*} [Field K] [Algebra ℝ K] {o : K → ℚ}
  {B : IntermediateField ℝ K} {l : List K} {g r : K}

theorem Moving.congr (h : Moving B o g l) {l' : List K}
    (hl : ∀ u, u ∈ l ↔ u ∈ l') : Moving B o g l' := by
  refine ⟨h.order,h.unit,h.pole,?_⟩
  exact fun v hv hn ho hb ha =>
    h.varies v ((hl _).mpr hv) hn ho (fun _ hu => hb _ ((hl _).mp hu))
      (fun _ hu => ha _ ((hl _).mp hu))

theorem Over.zero (B : IntermediateField ℝ K) {u : K} (hu : Higher o u 0) : Over B o u :=
  ⟨X,X_ne_zero,by rw [aeval_X]; exact hu⟩

theorem Over.one (B : IntermediateField ℝ K) (o : K → ℚ) : Over B o 1 :=
  ⟨X-1, by simpa using X_sub_C_ne_zero (1:B),by
    rw [map_sub,aeval_X,map_one,sub_self]; exact .zero _ _⟩

omit [Algebra ℝ K] in
theorem choose (o : K → ℚ) (l : List K) {u : K} (hu : u ∈ l) (hn : u ≠ 0) :
    ∃ r ∈ l, r ≠ 0 ∧ ∀ t ∈ l, OrdGe o t (o r) := by
  classical
  let s := l.toFinset.filter (· ≠ 0)
  have hs : s.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu,hn⟩⟩
  obtain ⟨v,hv,hmin⟩ := Finset.exists_min_image s o hs
  obtain ⟨hm,hv'⟩ := Finset.mem_filter.mp hv
  exact ⟨v,List.mem_toFinset.mp hm,hv',fun t ht => or_iff_not_imp_left.mpr fun h =>
    hmin t (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ht,h⟩)⟩

def entries (x : ℕ → K) : List K :=
  [x 4^2,x 5^2,x 12^2,x 40^2,x 41^2,x 42]

def norm (x : ℕ → K) := x 5^2+x 12^2

def weights : List ℕ := [4,5,12,40,41]

structure Scale (x : ℕ → K) (o : K → ℚ) (j : ℕ) : Prop where
  index : j ∈ weights
  nz : x j ≠ 0
  neg : o (x j) < 0
  bound : ∀ i ∈ weights, OrdGe o (x i) (o (x j))
  last : OrdGe o (x 42) (2*o (x j))

omit [Algebra ℝ K] in
theorem entry {x : ℕ → K} {i : ℕ} (hi : i ∈ weights) : x i^2 ∈ entries x := by
  simp only [weights,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [entries]

theorem Moving.scale {x : ℕ → K} (h : Moving B o (norm x) (entries x)) (hn : norm x ≠ 0) :
    ∃ j, Scale x o j := by
  have h₁ : ∃ u ∈ entries x, u ≠ 0 := by
    by_cases hp : x 5 = 0
    · have hy : x 12 ≠ 0 := by intro hy; simp [norm,hp,hy] at hn
      exact ⟨_,entry (x := x) (i := 12) (by decide),pow_ne_zero _ hy⟩
    exact ⟨_,entry (x := x) (i := 5) (by decide),pow_ne_zero _ hp⟩
  obtain ⟨u,hu,hu'⟩ := h₁
  obtain ⟨r,hr,hr',hb⟩ := choose o _ hu hu'
  have ho : o r < 0 := by
    have hg := (h.order.ge_add (hb _ (entry (x := x) (i := 5) (by decide)))
      (hb _ (entry (x := x) (i := 12) (by decide)))).resolve_left hn
    change o r ≤ o (norm x) at hg
    rw [h.pole] at hg
    linarith
  have hh : ∃ i ∈ weights, x i ≠ 0 ∧ o (x i^2) = o r := by
    by_contra hc
    have hs (i) (hi : i ∈ weights) : Higher o (x i^2/r) 0 := by
      by_cases hz : x i = 0
      · simp [hz,Higher]
      have hg := (hb _ (entry hi)).resolve_left (pow_ne_zero 2 hz)
      have he : o (x i^2) ≠ o r := fun he => hc ⟨i,hi,hz,he⟩
      exact Or.inr (by rw [h.order.div (pow_ne_zero 2 hz) hr']; exact sub_pos.mpr (lt_of_le_of_ne hg he.symm))
    have hv : r = x 42 := by
      by_contra hr₀
      have hmem : ∃ i ∈ weights, r = x i^2 := by
        simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hr
        simp only [weights,List.mem_cons,List.not_mem_nil,or_false]
        rcases hr with h|h|h|h|h|h
        · exact ⟨4,by simp,h⟩
        · exact ⟨5,by simp,h⟩
        · exact ⟨12,by simp,h⟩
        · exact ⟨40,by simp,h⟩
        · exact ⟨41,by simp,h⟩
        exact (hr₀ h).elim
      obtain ⟨i,hi,rfl⟩ := hmem
      have he := hs i hi
      rw [div_self hr'] at he
      exact lt_irrefl _ (h.order.one ▸ he.resolve_left one_ne_zero : (0:ℚ) < 0)
    apply h.varies _ hr hr' ho hb
    intro v hv'
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hv'
    rcases hv' with rfl|rfl|rfl|rfl|rfl|rfl
    · exact Over.zero B (hs 4 (by decide))
    · exact Over.zero B (hs 5 (by decide))
    · exact Over.zero B (hs 12 (by decide))
    · exact Over.zero B (hs 40 (by decide))
    · exact Over.zero B (hs 41 (by decide))
    rw [← hv,div_self hr']
    exact Over.one B o
  obtain ⟨j,hj,hz,he⟩ := hh
  rw [h.order.pow hz,Nat.cast_ofNat] at he
  refine ⟨j,hj,hz,by linarith,?_,(hb _ (show x 42 ∈ entries x by simp [entries])).mono he.le⟩
  intro i hi
  apply or_iff_not_imp_left.mpr
  intro hn'
  have hg := (hb _ (entry hi)).resolve_left (pow_ne_zero 2 hn')
  rw [h.order.pow hn',Nat.cast_ofNat] at hg
  linarith

end QS.IndependentClock.Slice
