module

public import QS.Proofs.MixedArcLastCombo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The final coefficient is 44 e y³. This precludes any surface with independent w and m. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d : ℚ}

namespace Large

variable (z : Large v I c w iw m f x y F 1)
include z


theorem impossible : False := by
  have hr := z.inputs.fd2_sum c
  rw [← z.s.sys.arc.df,Function.iterate_zero_apply] at hr
  have h1 := (((((v.num 24).bound.mul (v.real c.e)).mul z.s.hw.bound).mul z.hy.bound).mulS
    hr).mono (q := -3) (by norm_num)
  have h2 := ((((((v.num 1120).bound.div (v.num 3)).mul z.s.hiw.bound).mul
    (z.hy.bound.pow 4)).mulS z.dy2)).mono (q := -3) (by norm_num)
  have h3 := (((((v.num 146).bound.div (v.num 3)).mul (v.real c.e)).mul
    (z.hy.bound.pow 3)).mulS ((z.ratio.mul z.s.hiw.bound).mono (q := 0) (by norm_num))).mono
    (q := -3) (by norm_num)
  have hh : v.Small (44*algebraMap ℝ K c.e*y^3) (-3) := by
    convert ((z.combined.add h1).add h2).add h3 using 1
    rw [z.s.sys.arc.dm,eq_inv_of_mul_eq_one_right z.s.sys.arc.inv]
    have := z.s.sys.hw
    field_simp
    ring
  have he := ((v.num 44).mul (v.real_ne z.s.sys.he)).mul (z.hy.pow 3)
  exact he.absurd (by simpa using hh)

end Large

theorem Generic.impossible (s : Generic v I c w iw m f x y F) : False := by
  obtain ⟨b,z⟩ := s.large
  have he := z.degree
  subst b
  exact z.impossible

theorem System.mass_algebraic (s : System D I c w iw m f x y)
    (h : ClosedArc D I w m f x y F)
    (ha : ∀ a ∈ F, IsAlgebraic (base I w (x^2+y^2)) a)
    (hfg : ∃ S : Set K, S.Finite ∧ F = IntermediateField.adjoin ℝ S) :
    IsAlgebraic (coeff I w) m := by
  by_contra hm
  obtain ⟨v,_,hh⟩ := generic_place s h ha hfg hm
  exact hh.impossible

end
end QS.RankMixed.MixedArc
