module

public import QS.Proofs.MixedArcPoint
public import QS.Proofs.MixedArcTransport
public import QS.Proofs.MixedArcLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Supporting estimates for evaluating the obstruction to each local branch. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angular

variable {p : Germ K} {r θ : ℚ} {L l N g i a t Y u b : K} {c : Profile}

namespace Point

variable (h : Point p θ c L l N g i a t Y u b)

include h

theorem mass_jet (ht : p.Range t θ r) :
    p.Taylor t θ r (mass i l g a t Y) (2*i*l*g) a (-i*l*g*N) 0 0 := by
  have h1 := p.real (2:ℝ)⁻¹
  rw [map_inv₀,map_ofNat] at h1
  have hy : p.Taylor t θ r Y 1 0 (-N/2) 0 0 := by
    have hg : p.Reg (-N/2) := by rw [div_eq_mul_inv]; exact h.hN.neg.prod h1
    refine ⟨ht,p.one,(p.zero _).term,hg,(p.zero _).term,(p.zero _).term,?_⟩
    convert h.y_error.mono ht.le using 1
    unfold Germ.approx
    ring
  have h2 := (((p.num 2).prod h.hi).prod h.hl).prod h.hg.term
  have hv := (ht.arg.smul h.ha.term).add (hy.smul h2)
  refine (hv.congr ?_ ?_ ?_ ?_ ?_).out ?_
  all_goals try ring1
  unfold mass
  ring

open Polynomial

theorem pair_test (A B : Polynomial ℝ) {x : K} (hr : A.eval 1 ≠ 0)
    (he : aeval L A+aeval L B*N=x) : p.v.Exact x 0 := by
  rw [← he]
  apply h.free
  intro hz
  exact hr (by rw [hz,eval_zero])

end Point

end Angular

end
end QS.RankMixed.MixedArc
