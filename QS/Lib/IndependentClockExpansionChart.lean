module

public import QS.Lib.IndependentClockExpansionFirst
public import QS.Lib.IndependentClockExpansionSecond
import Mathlib.Algebra.CharP.IntermediateField

/-! A single pair of expansions at the two specified places. This chart
precedes the substitution for the moving third coordinate. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch

open ActiveClock ActiveClock.LogOrder MomentField Expansion

noncomputable section

variable {u : Site} {f : u.Fibre} (p : f.Watch)

structure Pair (M : Type) [Field M] where
  e : ℕ
  b : ℕ
  ep : 0 < e
  bp : 0 < b
  aligned : e ∣ b
  j : p.L →+* M
  ψ : u.Res →+* LaurentSeries M
  φ : u.Loc →+* PowerSeries (LaurentSeries M)
  clock : ψ f.t = HahnSeries.single (b:ℤ) 1
  regular : ∀ x a, Special p.ho x a →
    ∃ s : PowerSeries M, ψ x = HahnSeries.ofPowerSeries ℤ M s ∧ PowerSeries.constantCoeff s = j a
  fixed : ∀ x, f.D x = 0 → ∀ a, Special p.ho x a → ψ x = HahnSeries.C (j a)
  param : φ (Fibre.param u) = PowerSeries.X^e
  initial : ∀ x, PowerSeries.constantCoeff (φ x) = ψ (u.red x)
  base : ∀ x, u.germ x ∈ u.F → φ x = PowerSeries.C (ψ (u.red x))

theorem pair : ∃ (M : Type) (_ : Field M), Nonempty (p.Pair M) := by
  let := u.residue_char
  let := (u.constant.comp Complex.ofRealHom).toAlgebra
  have hd := f.real_deriv (fun _ => rfl)
  let F := invariants (fun x => f.D x)
  have ht : AtInfinity F f.t⁻¹ p.o :=
    ⟨p.ho,fun x hx => p.law.base _ ((QS.ClockExclusion.inv_mem_iff hd _).mp hx),
      by rw [p.ho.inv f.t_ne,p.law.time],inv_ne_zero f.t_ne⟩
  let := f.finite_clock (fun _ => rfl)
  obtain ⟨L,lf,la,hf,e,φ,ep,hφ,h₀,hc⟩ := u.first_series
  let := ((algebraMap u.Res L).comp (algebraMap ℝ u.Res)).toAlgebra
  let := charZero_of_injective_algebraMap (algebraMap u.Res L).injective
  let i : u.Res →ₐ[ℝ] L := ⟨algebraMap u.Res L,fun _ => rfl⟩
  obtain ⟨M,mf,s,hb⟩ := second e ep ht i (RingHom.finite_algebraMap.mpr hf)
  refine ⟨M,mf,⟨⟨e,s.b,ep,s.pos,hb,s.j,s.φ.comp i.toRingHom,(PowerSeries.map s.φ).comp φ,
    ?_,s.regular,fun x hx => s.fixed x ((QS.ClockExclusion.inv_mem_iff hd _).mpr hx),?_,?_,?_⟩⟩⟩
  · have hs := s.clock
    rw [inv_inv] at hs
    exact hs
  · rw [RingHom.comp_apply,hφ,map_pow,PowerSeries.map_X]
  · intro x
    rw [RingHom.comp_apply,← PowerSeries.coeff_zero_eq_constantCoeff_apply,PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply,h₀]
    rfl
  · intro x hx
    rw [RingHom.comp_apply,hc _ hx,PowerSeries.map_C]
    rfl

variable {p} {M : Type} [Field M] (a : p.Pair M)

theorem Pair.tick : a.φ f.tick = PowerSeries.C (HahnSeries.single (a.b:ℤ) 1) := by
  rw [a.base f.tick (u.clock_fields f.r).1, u.reduction]
  exact congrArg PowerSeries.C a.clock

theorem Pair.scalar (c : ℂ) :
    a.φ (baseMap u c) = PowerSeries.C (HahnSeries.C (a.j (p.ι c))) := by
  rw [a.base _ (by rw [base_germ]; exact C_mem _ _)]
  exact congrArg PowerSeries.C (a.fixed _ (f.c_D _) _ (p.val c))

theorem Pair.inputs :
    PowerSeries.constantCoeff (a.φ (f.localData 4)) = a.ψ f.x ∧
    PowerSeries.constantCoeff (a.φ (f.localData 5)) = a.ψ f.v ∧
    PowerSeries.constantCoeff (a.φ (f.localData 12)) = a.ψ f.y := by
  simp only [a.initial,u.reduction]
  simp only [f.data_map,f.data_X,f.data_U,f.data_T]
  exact ⟨rfl,rfl,rfl⟩

end
end QS.ClockExclusion.Site.Fibre.Watch
