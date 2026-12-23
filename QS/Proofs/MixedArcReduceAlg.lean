module

public import QS.Proofs.MixedArcReduceMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! A residue in a function field of one variable is algebraic over the residue of its coefficient field. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [Algebra ℝ K]

namespace Specialize

open QS.MomentField.Puiseux Polynomial

variable {p : Germ K} {R : Type u} [Field R] [Algebra ℝ R]
    {ψ : regular p →ₐ[ℝ] R} {D : R → R} {a b : K}
    {k : IntermediateField ℝ K} (h : Units p k) (r : Reduction ψ D)
    {L : IntermediateField ℝ R} (hr : ∀ x ∈ k, r.val x ∈ L)

namespace Units

def embed (h : Units p k) (r : Reduction ψ D) {L : IntermediateField ℝ R}
    (hr : ∀ x ∈ k, r.val x ∈ L) : k →+* L where
  toFun x := ⟨r.val x,hr x x.2⟩
  map_zero' := Subtype.ext r.zero
  map_one' := Subtype.ext r.one
  map_add' x y := Subtype.ext (r.add (h.reg x.2) (h.reg y.2))
  map_mul' x y := Subtype.ext (r.mul (h.reg x.2) (h.reg y.2))

include h

theorem regular_eval (ha : p.Reg a) (f : k[X]) : p.Reg (aeval a f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add]; exact hf.add hg
  | monomial n c => rw [aeval_monomial]; exact (h.reg c.2).prod (ha.power _)

include hr

theorem eval (ha : p.Reg a) (f : k[X]) :
    r.val (aeval a f) = aeval (r.val a) (f.map (h.embed r hr)) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add,r.add (h.regular_eval ha f) (h.regular_eval ha g),hf,hg,
      Polynomial.map_add,map_add]
  | monomial n c =>
    rw [aeval_monomial,Polynomial.map_monomial,aeval_monomial]
    exact (r.mul (h.reg c.2) (ha.power n)).trans (by rw [r.pow ha];rfl)

theorem algebraic {z : K} (ha : p.Reg a) (hz : p.v.Exact z (-1))
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ (insert z (k : Set K))) a) :
    IsAlgebraic L (r.val a) := by
  by_contra ht
  have he (f : k[X]) (hf : f ≠ 0) : p.v.Exact (aeval a f) 0 := by
    rcases (h.regular_eval ha f).cases with hv|he
    · have hq := r.van hv
      rw [h.eval r hr ha] at hq
      exact (ht ⟨_,(Polynomial.map_ne_zero hf),hq⟩).elim
    exact he
  have ht0 : a ∉ acl (k : Set K) := by
    rw [mem_acl,IntermediateField.adjoin_self]
    rintro ⟨f,hf,ha0⟩
    exact (he f hf).ne ha0
  have hza := (mem_acl _ _).mp (acl_exchange ((mem_acl _ _).mpr halg) ht0)
  have htr : ∀ x ∈ IntermediateField.adjoin ℝ (insert a (k : Set K)), x ≠ 0 → p.v.ord x = 0 := by
    intro x hx hn
    obtain ⟨f,g,hg,rfl⟩ := exists_rep_of_mem_adjoin_insert hx
    have hg' : g ≠ 0 := by intro e; rw [e,map_zero] at hg; contradiction
    have hf : f ≠ 0 := by intro e; rw [e,map_zero,zero_div] at hn; contradiction
    simpa only [sub_zero] using ((he f hf).div (he g hg')).ord_eq
  have hh := p.v.ho.ord_eq_zero_of_isAlgebraic_of_mem htr hz.ne hza
  linarith [hz.ord_eq]

end Units
end Specialize

end
end QS.RankMixed.MixedArc
