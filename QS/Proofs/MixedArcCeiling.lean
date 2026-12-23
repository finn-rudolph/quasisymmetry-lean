module

public import QS.Proofs.MixedArcOrdinary
public import QS.Proofs.MixedArcExcess
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Choose the largest of the two possible excess weights and eliminate it by rows 31 and 43. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]


variable {v : Place K} {c : Profile} {w iw m f x y T J : K}

open scoped Classical

private def excessOf (v : Place K) (a : K) (n i : ℤ) : ℚ :=
  if a = 0 then 0 else (-v.ord a-n) / i

private theorem excess_bound (s : Scale K) {a : K} {n i : ℤ} (hi : 0 < (i:ℚ))
    (hb : excessOf s.v a n i ≤ s.δ) : s.v.Bound a (s.wt n i) := by
  by_cases h : a = 0
  · exact Or.inl h
  rw [excessOf,ite_eq_right h,div_le_iff₀ hi] at hb
  right
  unfold Scale.wt
  linarith

private theorem excess_lt (s : Scale K) {a : K} {n i : ℤ} (hi : 0 < (i:ℚ)) (hp : 0 < s.δ)
    (ha : s.v.Small a (s.wt n i)) : excessOf s.v a n i < s.δ := by
  by_cases h : a = 0
  · simpa [excessOf,h] using hp
  rw [excessOf,ite_eq_right h,div_lt_iff₀ hi]
  have := ha.resolve_left h
  unfold Scale.wt at this
  linarith

theorem ordinary_ceiling (h : IsMovingArc v.D c w iw m f x y)
    (flow : SixStateFlow v.D c w iw m x y T J) (he : c.e ≠ 0)
    (hw : v.Exact w (-2)) (hg : v.Exact (x^2+y^2) (-2))
    (hx : v.Exact x (-1)) (hy : v.Bound y (-1)) (hm : v.Bound m (-1)) :
    v.Bound T (-1) ∧ v.Bound (fa v.D c w m x y) (-4) := by
  let t := excessOf v T 1 1
  let a := excessOf v (fa v.D c w m x y) 4 2
  let s : Scale K := ⟨v,max 0 (max t a),le_max_left _ _⟩
  have ht : t ≤ s.δ := le_trans (le_max_left _ _) (le_max_right _ _)
  have ha : a ≤ s.δ := le_trans (le_max_right _ _) (le_max_right _ _)
  have p : Orbit s c w iw m f x y T J :=
    ⟨h,flow,hw,hg,hx.bound,hy,hm,excess_bound s (by norm_num) ht,excess_bound s (by norm_num) ha⟩
  have hδ : s.δ = 0 := by
    by_contra hδ
    have hp := lt_of_le_of_ne s.nn (Ne.symm hδ)
    have h₁ : t < s.δ := excess_lt s (by norm_num) hp (p.excess hp he hx)
    have h₂ : a < s.δ := excess_lt s (by norm_num) hp (p.a_small hp).small
    exact (lt_irrefl s.δ) (max_lt hp (max_lt h₁ h₂))
  exact ⟨p.ht.mono (by norm_num [Scale.wt,hδ]),p.ha.mono (by norm_num [Scale.wt,hδ])⟩

theorem ordinary_exact (h : IsMovingArc v.D c w iw m f x y)
    (flow : SixStateFlow v.D c w iw m x y T J) (he : c.e ≠ 0) (hv : 0 < c.higher 0 4)
    (hw : v.Exact w (-2)) (hg : v.Exact (x^2+y^2) (-2))
    (hx : v.Exact x (-1)) (hy : v.Bound y (-1)) (hm : v.Exact m (-1)) : False := by
  obtain ⟨ht,ha⟩ := ordinary_ceiling h flow he hw hg hx hy hm.bound
  let s : Scale K := ⟨v,0,le_rfl⟩
  have p : Orbit s c w iw m f x y T J := ⟨h,flow,hw,hg,hx.bound,hy,hm.bound,
    ht.mono (by norm_num [Scale.wt,s]),ha.mono (by norm_num [Scale.wt,s])⟩
  exact p.simultaneous_false he hv hm rfl

end
end QS.RankMixed.MixedArc
