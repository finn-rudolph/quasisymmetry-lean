module

public import QS.Proofs.AlgSignedLimitVariation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Take ε to be the largest of the three deviations. At least one
first coefficient is nonzero. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K ε x y z : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {a b L : ℂ} {p : Clock K E o}

omit [Algebra ℂ R] in
private theorem choose_three (x y z : R) (h : x ≠ 0) (o : R → ℚ) :
    ∃ ε : R, ε ≠ 0 ∧ (ε=x ∨ ε=y ∨ ε=z) ∧
      OrdGe o x (o ε) ∧ OrdGe o y (o ε) ∧ OrdGe o z (o ε) := by
  obtain ⟨u,hu,he,hx,hy⟩ : ∃ u, u ≠ 0 ∧ (u=x ∨ u=y) ∧
      OrdGe o x (o u) ∧ OrdGe o y (o u) := by
    by_cases ht : OrdGe o y (o x)
    · exact ⟨x,h,.inl rfl,.of_eq rfl,ht⟩
    exact ⟨y,fun hz => ht (.inl hz),.inr rfl,
      .inr (le_of_not_ge fun hv => ht (.inr hv)),.of_eq rfl⟩
  by_cases ht : OrdGe o z (o u)
  · exact ⟨u,hu,he.imp_right Or.inl,hx,hy,ht⟩
  have hh : o z ≤ o u := le_of_not_ge fun hv => ht (.inr hv)
  exact ⟨z,fun hz => ht (.inl hz),.inr (.inr rfl),hx.mono hh,hy.mono hh,.of_eq rfl⟩

theorem Scale.residue (s : Scale p ε L) (h : Tend p x a)
    (ho : OrdGe o (x-algebraMap ℂ R a) (o ε)) :
    ∃ u, Var s x a u ∧ (ε=x-algebraMap ℂ R a → u=1) := by
  obtain ⟨u,hu⟩ := p.ring_mem (y := (x-algebraMap ℂ R a)/ε)
    (by simpa only [sub_self] using p.order.ge_div ho s.ne)
  refine ⟨u,⟨h,hu⟩,fun he => hu.transfer (Tend.one p) ?_⟩
  rw [←he,div_self s.ne]

theorem scale_three (hx : Tend p x a) (hy : Tend p y b) (hz : Tend p z 0)
    (hn : x ≠ algebraMap ℂ R a) :
    ∃ (ε : R) (L : ℂ) (s : Scale p ε L) (u v w : ℂ),
      Var s x a u ∧ Var s y b v ∧ Var s z 0 w ∧ (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) := by
  obtain ⟨ε,hε,ht,h₁,h₂,h₃⟩ := choose_three (x-algebraMap ℂ R a) (y-algebraMap ℂ R b)
    (z-algebraMap ℂ R 0) (sub_ne_zero.mpr hn) o
  have hs : Tend p ε 0 := by
    rw [Tend.small]
    rcases ht with rfl|rfl|rfl
    · exact hx
    · exact hy
    · exact hz
  let s : Scale p ε (-(o ε:ℂ)) := ⟨hε,hs,p.log hε⟩
  obtain ⟨u,hu,eu⟩ := s.residue hx h₁
  obtain ⟨v,hv,ev⟩ := s.residue hy h₂
  obtain ⟨w,hw,ew⟩ := s.residue hz h₃
  refine ⟨_,_,s,u,v,w,hu,hv,hw,?_⟩
  rcases ht with he|he|he
  · exact .inl (by rw [eu he];exact one_ne_zero)
  · exact .inr (.inl (by rw [ev he];exact one_ne_zero))
  exact .inr (.inr (by rw [ew he];exact one_ne_zero))


end

end QS.ParticularAlg.ConicEnd
