module

public import QS.Proofs.MixedArcRoughEnd
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Choose the least derivative degree compatible with x, Dx and a, subject to the two structural lower bounds. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

variable {s : Rise K} {b r : ℚ}


theorem augment {a : K} {u q t : ℚ} (hr : r ≤ u) (ht : 0 < t)
    (ha : v.Bound a (-(q+t*u))) :
    ∃ r' : ℚ, r ≤ r' ∧ r' ≤ u ∧ v.Bound a (-(q+t*r')) ∧
      (r' = r ∨ v.Exact a (-(q+t*r'))) := by
  rcases v.cases_bound a (-(q+t*r)) with hb|⟨d,he,hlt⟩
  · exact ⟨r,le_rfl,hr,hb,.inl rfl⟩
  have hu := he.le ha
  have hh : -(q+t*((-d-q)/t)) = d := by field_simp; ring
  rw [← hh] at he
  refine ⟨(-d-q)/t,(le_div_iff₀ ht).mpr ?_,(div_le_iff₀ ht).mpr ?_,he.bound,.inr he⟩
  all_goals linarith

namespace Large

variable (z : Large v I c w iw m f x y F b)
include z


theorem a0 (hb : 3/2 ≤ b) : v.Bound (fa v.D c w m x y) (-(b+3*(b-1))) := by
  let s : Rise K := ⟨v,max 0 (b-1)⟩
  have hr : s.r = b-1 := max_eq_right (by linarith)
  have p : Sweep s I c w iw m f x y F b := z.initial
  have h1 := ((p.hx.mul p.hy.next.next).up (p := b+3*(b-1)) (by linarith)).sub
    ((p.hy.mul p.hx.next.next).up (by linarith))
  have h2 := (h1.sub (((((s.num 2).mul p.hx).mul p.hx.next).mul p.hy).up (by linarith))).add
    ((((s.num 2).mul (p.hx.pow 2)).mul p.hy.next).up (by push_cast;linarith))
  have h3 := (h2.sub (((p.hw.mul p.hx).mul p.hy).up (by linarith))).add
    (((p.hw.mul p.hy.next).mul (fourthRate s)).up (by linarith))
  have h4 := h3.sub (((((s.num 3).mul (s.real c.e)).mul p.hx).mul (halfRate s)).up
    (by linarith))
  rw [z.shear]
  simp only [div_eq_mul_inv]
  exact h4.bd

theorem choose (hb : 3/2 ≤ b) :
    ∃ r, Rough ⟨v,r⟩ I c w iw m f x y F b ∧
      (r=1/2 ∨ b=4*r ∨ v.Exact x (-r) ∨ v.Exact (v.D x) (-(2*r)) ∨
        v.Exact (fa v.D c w m x y) (-(b+3*r))) := by
  have he : max 0 (b-1) = b-1 := max_eq_right (by linarith)
  have hx := z.hx
  have hu := z.shift z.s.field.mx hx
  rw [he] at hx hu
  obtain ⟨t,ht,ht',hx',ex⟩ := augment (a := x) (v := v) (q := 0) (t := 1)
    (max_le (by linarith : (1:ℚ)/2 ≤ b-1) (by linarith : b/4 ≤ b-1))
    (by norm_num) (by simpa using hx)
  obtain ⟨u,hu',hu'',hb',eb⟩ := augment (q := 0) (t := 2) ht' (by norm_num)
    (hu.mono (by linarith))
  obtain ⟨r,hr,hr',ha',ea⟩ := augment (q := b) (t := 3) hu'' (by norm_num) (z.a0 hb)
  have ht1 := (le_max_left _ _).trans ht
  have ht2 := (le_max_right _ _).trans ht
  simp only [zero_add,one_mul] at hx' hb' ex eb
  refine ⟨r,⟨z,by linarith,show 1/2 ≤ r by linarith,show r < b by linarith,
    show b ≤ 4*r by linarith,hx'.mono (by linarith),hb'.mono (by linarith),ha'⟩,?_⟩
  rcases ea with rfl|ea
  · rcases eb with rfl|eb
    · rcases ex with rfl|ex
      · rcases max_choice ((1:ℚ)/2) (b/4) with h|h
        · exact .inl h
        · exact .inr (.inl (by linarith))
      exact .inr (.inr (.inl ex))
    exact .inr (.inr (.inr (.inl eb)))
  exact .inr (.inr (.inr (.inr ea)))

end Large

end
end QS.RankMixed.MixedArc
