module

public import QS.Proofs.AlgSignedLimitSelect
public import QS.Proofs.AlgSignedLimitRank
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At an exceptional direction, a nonzero first correction would
give a kernel vector for LinearRows. With no correction the original
normalized norm is a negative constant, violating the real centre. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R] {K G a b v w : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {d c : ℂ}

theorem obstructs_positive {g : ℂ} (hp : 0 < g.re ∧ g.im=0)
    (ho : obstruction g = 0) : False := by
  have hg : g = (g.re:ℂ) := Complex.ext rfl (by simp [hp.2])
  have he : 0 < (obstruction g).re := by
    rw [hg]
    have hh := hp.1
    norm_num [obstruction,pow_succ,Complex.mul_re,Complex.mul_im]
    positivity
  rw [ho,Complex.zero_re] at he
  exact lt_irrefl _ he

theorem impossible (s : System K E o G a b v w d c) : False := by
  obtain ⟨ha,hv,hd,x,g,hx,hg,vb,_,vg,ht⟩ := select s
  subst a
  subst v
  obtain ⟨hf,eg,ed⟩ := constant_rows hx ht
  have hn : normed K G ≠ algebraMap ℂ R g := by
    intro h
    apply obstructs_positive (s.positive _ h)
    rw [eg]
    exact obstructed hf
  obtain ⟨ε,L,t,Y,X,Z,hY,hX,hZ,hne⟩ := scale_three vg vb (s.toClock.zlim c) hn
  have hW := var_w hx hX hd
  have h₁ := variations s.law s.nonzero hg hX hW hY hZ
  obtain ⟨h₁,h₂,h₃⟩ := full_rank hf (reduced_linear hx hg hf eg ed h₁) (var_z hZ)
  rcases hne with h|h|h
  · exact h h₂
  · exact h h₁
  · exact h h₃


end

end QS.ParticularAlg.ConicEnd
