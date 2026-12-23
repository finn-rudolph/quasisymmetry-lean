module

public import QS.Proofs.MixedArcPair
public import QS.Lib.MomentFieldValuationBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! An order-preserving derivation killing the residues of the coefficient field kills every residue on an algebraic curve. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField QS.MomentField.Puiseux Polynomial

variable {p : Germ K} {k : IntermediateField ℝ K} {x z : K}

structure Quiet (p : Germ K) (k : IntermediateField ℝ K) : Prop where
  sub : k ≤ p.F
  unit : ∀ c ∈ k, c ≠ 0 → p.v.ord c = 0
  deriv : ∀ c ∈ k, p.Van (p.D c)

namespace Quiet

variable (h : Quiet p k) (hx : p.Reg x)

include h

theorem reg (a : k) : p.Reg (algebraMap k K a) := by
  refine ⟨h.sub a.2,?_⟩
  by_cases h0 : (a:K) = 0
  · exact Or.inl h0
  exact Or.inr (h.unit _ a.2 h0).ge

include hx

theorem eval_reg (f : Polynomial k) : p.Reg (aeval x f) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb => rw [map_add]; exact ha.add hb
  | monomial n a => rw [aeval_monomial]; exact (h.reg a).prod (hx.power n)

theorem eval_rate (f : Polynomial k) :
    p.Van (p.D (aeval x f) - aeval x f.derivative * p.D x) := by
  induction f using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add,derivative_add,map_add,p.hd.add]
    convert ha.add hb using 1; ring
  | monomial n a =>
    rw [aeval_monomial,derivative_monomial,aeval_monomial,p.hd.mul]
    convert (h.deriv _ a.2).prod (hx.power n) using 1
    rcases n with _ | n
    · simp [p.hd.one]
    · rw [p.hd.pow]
      simp only [map_mul,map_natCast,Nat.add_sub_cancel,IntermediateField.algebraMap_apply]
      push_cast
      ring

theorem eval_unit (hd : p.v.Exact (p.D x) 0) (f : Polynomial k) (hf : f ≠ 0) :
    p.v.Exact (aeval x f) 0 := by
  by_cases hc : f.natDegree = 0
  · have hn : f.coeff 0 ≠ 0 := by
      intro he
      apply hf
      exact (eq_C_of_natDegree_eq_zero hc).trans (by rw [he,map_zero])
    rw [eq_C_of_natDegree_eq_zero hc,aeval_C]
    have hn' := (map_ne_zero_iff _ (algebraMap k K).injective).mpr hn
    exact ⟨hn',h.unit _ (f.coeff 0).2 hn'⟩
  have hh := eval_unit hd f.derivative (derivative_ne_zero.mpr hc)
  rcases (h.eval_reg hx f).cases with he|he
  · have hd' := he.deriv.undo (h.eval_rate hx f)
    exact ((hh.mul hd).absurd (by rw [zero_add]; exact hd'.sm)).elim
  · exact he
termination_by f.natDegree
decreasing_by exact natDegree_derivative_lt hc

theorem on_curve (hz : p.v.Exact z (-1))
    (ha : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) x) :
    p.Van (p.D x) := by
  rcases hx.deriv.cases with hv|hd
  · exact hv
  have ht : x ∉ acl (k : Set K) := by
    rw [mem_acl,IntermediateField.adjoin_self]
    rintro ⟨f,hf,he⟩
    exact (h.eval_unit hx hd f hf).ne he
  have hza := (mem_acl _ _).mp (acl_exchange ((mem_acl _ _).mpr ha) ht)
  have htr : ∀ c ∈ IntermediateField.adjoin ℝ (insert x (k : Set K)), c ≠ 0 → p.v.ord c = 0 := by
    intro c hmem hn
    obtain ⟨f,g,hg,rfl⟩ := exists_rep_of_mem_adjoin_insert hmem
    have hg' : g ≠ 0 := by intro e; rw [e,map_zero] at hg; contradiction
    have hf : f ≠ 0 := by intro e; rw [e,map_zero,zero_div] at hn; contradiction
    simpa only [sub_zero] using ((h.eval_unit hx hd f hf).div (h.eval_unit hx hd g hg')).ord_eq
  have he := p.v.ho.ord_eq_zero_of_isAlgebraic_of_mem htr hz.ne hza
  exact (by linarith [hz.ord_eq] : False).elim

end Quiet

end
end QS.RankMixed.MixedArc
