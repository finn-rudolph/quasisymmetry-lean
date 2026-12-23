module

public import QS.Lib.IndependentClockExclusionLocalD
public import QS.Lib.IndependentClockExclusionRegular
import QS.Lib.MomentFieldValuationBridge
import Mathlib.Tactic.Linarith

/-! Algebraicity of every element of the residue field over the
image of the coefficients. Exchange would otherwise make the order
trivial on a field over which the pole itself is algebraic. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux
  Polynomial IntermediateField IsLocalRing

theorem polynomial_residue {K : Type*} [Field K] [Algebra ℝ K]
    {F : IntermediateField ℝ K} {o : K → ℚ} {k x : K}
    (p : AtInfinity F k o) (h : IsAlgebraic (Extension F k) x)
    (hb : OrdGe o x 0) : ∃ q : F[X], q ≠ 0 ∧ Higher o (aeval x q) 0 := by
  by_contra he
  have ht : Transcendental F x := by
    rintro ⟨q,hq,hv⟩
    exact he ⟨q,hq,.inl hv⟩
  have hu (q : F[X]) (hq : aeval x q ≠ 0) : o (aeval x q) = 0 := by
    refine le_antisymm (le_of_not_gt ?_) ((p.eval_bound hb q).resolve_left hq)
    exact fun hv => he ⟨q,fun hq' => hq (by rw [hq',map_zero]),.inr hv⟩
  have hf : ∀ a ∈ Extension F x, a ≠ 0 → o a = 0 := by
    intro a ha hn
    obtain ⟨r,s,hs,rfl⟩ := exists_rep_of_mem_adjoin_insert ha
    have hr : aeval x r ≠ 0 := fun h => hn (by rw [h,zero_div])
    rw [p.order.div hr hs,hu r hr,hu s hs,sub_self]
  have hk : IsAlgebraic (Extension F x) k :=
    algebraic_exchange (S := (F : Set K)) (by rwa [adjoin_self]) h
  have hv := p.order.ord_eq_zero_of_isAlgebraic_of_mem hf p.ne hk
  linarith [p.pole]

namespace Site

open ActiveClock.Torsion

noncomputable section

variable (u : Site)

theorem coeff_mem {x : Ser} (hx : x ∈ u.F) : x ∈ u.E :=
  u.finite.choose (le_over hx)

def coeffLift : realBase u.F →+* u.Loc where
  toFun x := u.lift x (u.coeff_mem x.property) (u.bounded x.property)
  map_zero' := u.germ_inj rfl
  map_one' := u.germ_inj rfl
  map_add' _ _ := u.germ_inj rfl
  map_mul' _ _ := u.germ_inj rfl

theorem res_algebraic [Algebra ℝ u.Res] {B : IntermediateField ℝ u.Res}
    (hb : ∀ x, u.red (u.coeffLift x) ∈ B) (z : u.Res) : IsAlgebraic B z := by
  obtain ⟨x,rfl⟩ := (show Function.Surjective u.red from residue_surjective) z
  obtain ⟨q,hq,hz⟩ := polynomial_residue u.place (u.alg (u.germ_mem x)) (u.germ_bound x)
  let f : realBase u.F →+* B := (u.red.comp u.coeffLift).codRestrict B.toSubring hb
  let := u.coeffLift.toAlgebra
  have hi : (algebraMap B u.Res).comp f = u.red.comp (algebraMap (realBase u.F) u.Loc) := rfl
  have hj : (algebraMap (realBase u.F) Ser).comp (RingHom.id (realBase u.F)) =
      u.germ.comp (algebraMap (realBase u.F) u.Loc) := rfl
  refine ⟨q.map f,fun he => hq (Polynomial.map_injective f f.injective
    (he.trans (Polynomial.map_zero f).symm)),?_⟩
  have he : u.germ (aeval x q) = aeval (u.germ x) q := by
    simpa only [Polynomial.map_id] using! map_aeval_eq_aeval_map hj q x
  rw [← map_aeval_eq_aeval_map hi,u.red_zero,he]
  exact hz

end
end Site
end QS.ClockExclusion
