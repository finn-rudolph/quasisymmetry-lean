module

public import QS.Lib.MixedArcTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Choose the first nonvanishing term jointly for two angular deviations and a power of t. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]

variable {p : Germ K} {θ r : ℚ} {t z j w : K}

structure FirstTerm (p : Germ K) (r : ℚ) (z j w : K) : Prop where
  left : p.Term r z
  right : p.Term r j
  last : p.Term r w
  nonzero : p.Err r z → p.Err r j → p.Err r w → False

private theorem not_small {x : K} (hx : p.v.Exact x r) (he : p.Err r x) : False :=
  he.sm.elim hx.ne (fun h => (ne_of_lt h) hx.ord_eq.symm)

theorem first_term (hz : p.Van z) (hj : p.Van j) (hw : p.v.Exact w θ)
    (mw : w ∈ p.F) (ht : 0 < θ) :
    ∃ r, 0 < r ∧ r ≤ θ ∧ FirstTerm p r z j w := by
  have tw : p.Term θ w := ⟨mw,hw.bound⟩
  rcases p.v.cases_bound z θ with h|⟨s,hs,lt⟩
  · rcases p.v.cases_bound j θ with h'|⟨q,hq,lt⟩
    · exact ⟨θ,ht,le_rfl,⟨hz.mem,h⟩,⟨hj.mem,h'⟩,tw,fun _ _ => not_small hw⟩
    · have hq0 : 0 < q := by
        rw [← hq.ord_eq]; exact hj.sm.resolve_left hq.ne
      exact ⟨q,hq0,lt.le,⟨hz.mem,h.mono lt.le⟩,⟨hj.mem,hq.bound⟩,tw.mono lt.le,
        fun _ he _ => not_small hq he⟩
  · rcases p.v.cases_bound j s with h'|⟨q,hq,lt'⟩
    · have hs0 : 0 < s := by
        rw [← hs.ord_eq]; exact hz.sm.resolve_left hs.ne
      exact ⟨s,hs0,lt.le,⟨hz.mem,hs.bound⟩,⟨hj.mem,h'⟩,tw.mono lt.le,
        fun he _ _ => not_small hs he⟩
    · have hq0 : 0 < q := by
        rw [← hq.ord_eq]; exact hj.sm.resolve_left hq.ne
      exact ⟨q,hq0,lt'.le.trans lt.le,⟨hz.mem,hs.bound.mono lt'.le⟩,⟨hj.mem,hq.bound⟩,
        tw.mono (lt'.le.trans lt.le),fun _ he _ => not_small hq he⟩

variable {u b A B C E F H : K}

theorem choose_deviations (mt : t ∈ p.F) (ht : p.v.Exact t θ) (hθ : 0 < θ)
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ 3)
    (ua : p.Van (u-A)) (be : p.Van (b-E))
    (ha : p.Reg A) (hb : p.Reg B) (hc : p.Reg C)
    (he : p.Reg E) (hf : p.Reg F) (hh : p.Reg H) :
    ∃ r z j, p.Taylor t θ r u A B C 0 z ∧ p.Taylor t θ r b E F H 0 j ∧
      r ≤ n*θ ∧ FirstTerm p r z j (t^n) ∧ z = u-(A+B*t+C*t^2) ∧ j = b-(E+F*t+H*t^2) := by
  have st : p.Van t := ⟨mt,ht.bound.small hθ⟩
  have st₂ : p.Van (t^2) := by rw [sq]; exact st.prod st.term
  have hz : p.Van (u-(A+B*t+C*t^2)) := by
    convert (ua.sub (st.smul hb)).sub (st₂.smul hc) using 1; ring
  have hj : p.Van (b-(E+F*t+H*t^2)) := by
    convert (be.sub (st.smul hf)).sub (st₂.smul hh) using 1; ring
  obtain ⟨r,hr,hle,h0⟩ := first_term hz hj (ht.pow n) (pow_mem mt n)
    (mul_pos (by exact_mod_cast hn) hθ)
  have hd : p.Range t θ r :=
    ⟨⟨mt,ht.bound⟩,hr,hle.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn') hθ.le)⟩
  exact ⟨r,_,_,hd.deviation ha hb hc h0.left,hd.deviation he hf hh h0.right,hle,h0,rfl,rfl⟩

end
end QS.RankMixed.MixedArc
