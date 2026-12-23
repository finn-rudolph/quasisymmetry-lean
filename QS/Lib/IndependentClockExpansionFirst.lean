module

public import QS.Lib.IndependentClockExpansionResidue
public import QS.Lib.IndependentClockExclusionLossEnd
public import QS.Lib.IndependentClockExclusionStationEnd
import Mathlib.Algebra.CharP.IntermediateField

/-! The first expansion at the prescribed curvature pole. The base is
the clock field in dimension two and contains tilt in dimension three. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock ActiveClock.LogOrder ActiveClock.Torsion MomentField
  IntermediateField IsLocalRing Expansion

noncomputable section

namespace Site

variable (u : Site)

def embed : u.E →ₐ[ℝ] Ser where
  toRingHom := u.E.val.toRingHom
  commutes' a := by
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
    change u.E.val (algebraMap ℂ u.E (algebraMap ℝ ℂ a)) = _
    rw [AlgHom.commutes,algebraMap_C]
def baseE : IntermediateField ℝ u.E := (realBase u.F).comap u.embed
def poleE : u.E := ⟨u.k,u.state_k⟩

theorem at_pole : AtInfinity u.baseE u.poleE (fun x : u.E => u.o x) :=
  ⟨u.restricted,fun x hx hn => u.unit (y := (x : Ser)) hx (fun e => hn (Subtype.ext e)),
    u.ok,fun h => u.kn (congrArg Subtype.val h)⟩

theorem image_base : u.baseE.map u.embed = realBase u.F := by
  rw [baseE,map_comap_eq,inf_eq_left]
  exact fun a h => ⟨⟨a,u.coeff_mem h⟩,rfl⟩

theorem image_over : (Extension u.baseE u.poleE).map u.embed =
    realBase (over u.F u.k) := by
  rw [realBase_over,Extension,Extension,adjoin_map,Set.image_insert_eq,
    ← IntermediateField.coe_map,u.image_base]
  rfl

private theorem transfer {A B C D : Type} [Field A] [Field B] [Field C] [Field D]
    [Algebra A B] [Algebra C D] (i : A →+* C) (hi : Function.Surjective i)
    (j : D →+* B) (hj : Function.Surjective j)
    (h : ∀ a, j (algebraMap C D (i a)) = algebraMap A B a)
    (hf : FiniteDimensional C D) : FiniteDimensional A B := by
  change Module.Finite A B
  rw [← RingHom.finite_algebraMap,show algebraMap A B =
    j.comp ((algebraMap C D).comp i) from RingHom.ext fun a => (h a).symm]
  exact (RingHom.Finite.of_surjective j hj).comp
    ((RingHom.finite_algebraMap.mpr hf).comp (RingHom.Finite.of_surjective i hi))

theorem finite_pole : FiniteDimensional (Extension u.baseE u.poleE) u.E := by
  let G := Extension u.baseE u.poleE
  let L := over u.F u.k
  obtain ⟨hle,hfin⟩ := (show ∃ h : L ≤ u.E, FiniteDimensional L (extendScalars h) from u.finite)
  let i : G →+* L := (u.embed.toRingHom.comp G.val.toRingHom).codRestrict L.toSubring
    (fun x => show u.embed x ∈ realBase L from u.image_over ▸
      (IntermediateField.mem_map G).mpr ⟨x,x.2,rfl⟩)
  have hi : Function.Surjective i := by
    intro x
    have hx : (x:Ser) ∈ realBase (over u.F u.k) := x.2
    rw [← u.image_over] at hx
    obtain ⟨y,hy,he⟩ := (IntermediateField.mem_map _).mp hx
    exact ⟨⟨y,hy⟩,Subtype.ext he⟩
  let j : (extendScalars hle) →+* u.E := RingHom.id u.E
  exact @transfer G u.E L (extendScalars hle) _ _ _ _ _ _
    i hi j (fun a => ⟨a,rfl⟩) (fun _ => rfl) hfin

theorem reduction {x : u.Loc} : u.red x = u.ρ (u.germ x) := by
  rw [(show u.Good (u.germ x) from ⟨u.germ_mem x,u.germ_bound x⟩).value]
  rfl

theorem first_series :
    ∃ (L : Type) (_ : Field L) (_ : Algebra u.Res L), FiniteDimensional u.Res L ∧
      ∃ (e : ℕ) (φ : u.Loc →+* PowerSeries L), 0 < e ∧
        φ (Fibre.param u) = PowerSeries.X^e ∧
        (∀ y, PowerSeries.constantCoeff (φ y) = algebraMap u.Res L (u.red y)) ∧
        (∀ y, u.germ y ∈ u.F → φ y = PowerSeries.C (algebraMap u.Res L (u.red y))) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let := u.finite_pole
  obtain ⟨l,h⟩ := lattice u.at_pole
  obtain ⟨L,lf,la,hf,φ,hφ,h₀,hc⟩ := l.normalized (Fibre.param u) rfl
  exact ⟨L,lf,la,hf,l.e,φ,l.pos,hφ,h₀,fun y hy => hc y (h y hy)⟩

namespace Fibre

variable {u} (f : u.Fibre) [Algebra ℝ u.Res]

theorem finite_clock (he : ∀ a : ℝ, algebraMap ℝ u.Res a = u.constant a) :
    FiniteDimensional (Extension (invariants fun x => f.D x) f.t⁻¹) u.Res := by
  let := u.finite_pole
  let B := Extension (invariants (fun x => f.D x)) f.t⁻¹
  have h := f.real_deriv he
  have ht : f.t ∈ B := by simpa only [inv_inv] using (inv_mem (show f.t⁻¹ ∈ B from variable_mem))
  have hi : f.ratio ∈ B := base_le ((QS.ClockExclusion.inv_mem_iff h _).mpr f.invariant)
  have hc (z : ℂ) : u.constant z ∈ B := base_le ((QS.ClockExclusion.inv_mem_iff h _).mpr (f.c_D _))
  have hx : f.x ∈ B := by
    rw [f.solve]
    exact div_mem (add_mem (one_mem _) (mul_mem hi (pow_mem ht _)))
      (sub_mem (one_mem _) (mul_mem hi (pow_mem ht _)))
  refine @finite_residue _ _ _ _ _ _ u.at_pole u.finite_pole (inferInstanceAs (Algebra ℝ u.Res)) B ?_
  rintro a ha _ ⟨y,rfl,rfl⟩
  let a : u.Loc := y
  change u.red a ∈ B
  rw [u.reduction]

  have hm : u.germ a ∈ u.F := ha
  have hp : u.d.pairClockAt u.s ∈ u.F := u.overClock (IndependentClock.pairClock_mem _ _)
  have hn : IndependentClock.signedClock u.d u.s ∈ u.F := u.overClock (IndependentClock.signed_mem _ _)
  have ht' : u.ρ (IndependentClock.signedClock u.d u.s) ∈ B := by
    unfold t clock at ht
    split at ht
    · rw [u.ρ_inv hn] at ht
      simpa only [inv_inv] using inv_mem ht
    exact ht
  have h₀ : u.ρ (u.d.pairClockAt u.s) ∈ B := by
    unfold IndependentClock.signedClock at ht'
    split at ht'
    · rw [u.ρ_inv hp] at ht'
      simpa only [inv_inv] using inv_mem ht'
    exact ht'
  have hclock : ∀ a ∈ u.d.pairClockField u.s, u.ρ a ∈ B :=
    fun _ ha => adjoin_image (S := {u.d.pairClockAt u.s}) u.overClock hc
      (by rintro _ rfl; exact h₀) ha
  rcases u.shape with h|h
  · rw [h.1] at hm
    exact hclock _ hm
  have hh : over (u.d.pairClockField u.s) u.x = u.F := h.1.symm
  rw [← hh] at hm
  refine adjoin_image hh.le hc ?_ hm
  rintro b (rfl|hb)
  · have hv : u.Good (u.rate f.r) := u.good_base (C_mem _ _)
    have hv' : u.ρ (u.rate f.r) ∈ B := by rw [rate,u.ρ_c]; exact hc _
    have ht'' := mul_mem hx hv'
    rw [x,← f.x_good.prod hv,show u.X f.r*u.rate f.r = u.x from
      div_mul_cancel₀ _ (u.rate_ne _)] at ht''
    exact ht''
  exact hclock _ hb

end Fibre
end Site
end
end QS.ClockExclusion
