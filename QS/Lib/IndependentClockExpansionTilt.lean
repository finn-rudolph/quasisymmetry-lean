module

public import QS.Lib.IndependentClockExpansionTaylor
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Ring

/-! The auxiliary logarithmic derivative in independent tilt, holding
the clock and H fixed. Its binomial series implements X ↦ X(1+W). -/

public section

namespace QS.ClockExclusion.Site.Fibre

open ActiveClock ActiveClock.LogOrder ActiveClock.Torsion IndependentClock
  MomentField MomentField.Puiseux IntermediateField Expansion

variable {u : Site} (f : u.Fibre)

theorem base_partial (hf : u.free) :
    ∃ d : u.E → u.E, IsDerivOn u.baseE d ∧
      (∀ a, d (baseMap u a) = 0) ∧ d f.tick = 0 ∧ d (f.localData 4) = f.localData 4 := by
  classical
  let L := realBase (u.d.pairClockField u.s)
  have ht : Transcendental L u.x :=
    fun ha => hf.2 (algebraic_mono (clock_le_base u.d u.s) ha)
  obtain ⟨d,h,hc,hx⟩ := exists_derivOn_adjoin_transcendental (isDerivOn_zero L) ht
    (u := u.x) variable_mem
  have he : adjoin ℝ (insert u.x (L : Set Ser)) = realBase u.F := by
    rw [hf.1,realBase_over]
    rfl
  rw [he] at h
  let δ (a : u.E) : u.E := if ha : a ∈ u.baseE then
    ⟨d (u.embed a),u.coeff_mem (h.mem _ ha)⟩ else 0
  have lift (x : u.E) (hx : x ∈ u.baseE) : u.embed (δ x) = d (u.embed x) := by
    unfold δ
    rw [dite_eq_left hx]
    rfl
  have const (x : u.E) (hx : u.embed x ∈ L) : δ x = 0 := by
    apply (show Function.Injective u.embed from u.embed.injective)
    rw [lift _ (show x ∈ u.baseE from u.overClock hx),hc _ hx,map_zero]
  refine ⟨δ,⟨?_,?_,?_,?_⟩,fun a => const _ (C_mem _ _),?_,?_⟩
  · intro x hx'
    change u.embed (δ x) ∈ realBase u.F
    rw [lift _ hx']
    exact h.mem _ hx'
  · intro x hx' y hy
    apply (show Function.Injective u.embed from u.embed.injective)
    rw [lift _ (add_mem hx' hy),map_add,map_add,lift _ hx',lift _ hy]
    exact h.add _ hx' _ hy
  · intro x hx' y hy
    apply (show Function.Injective u.embed from u.embed.injective)
    rw [lift _ (mul_mem hx' hy),map_mul,map_add,map_mul,map_mul,lift _ hx',lift _ hy]
    exact h.mul _ hx' _ hy
  · intro a
    apply const
    rw [AlgHom.commutes]
    exact L.algebraMap_mem a
  · apply const
    change u.clock f.r ∈ u.d.pairClockField u.s
    unfold clock
    split
    · exact inv_mem (signed_mem _ _)
    exact signed_mem _ _
  · have hX : u.embed (f.localData 4) = u.X f.r := by
      change u.germ (f.localData 4) = _
      rw [f.data_map,f.data_X]
    have hn : u.rate f.r ∈ realBase u.F := C_mem _ _
    have hb : (f.localData 4 : u.E) ∈ u.baseE := by
      change u.embed (f.localData 4) ∈ realBase u.F
      rw [hX]
      exact div_mem (u.fixed_base hf) hn
    apply (show Function.Injective u.embed from u.embed.injective)
    rw [lift _ hb,hX]
    change d (u.x/u.rate f.r) = u.x/u.rate f.r
    rw [div_eq_mul_inv,h.mul _ (u.fixed_base hf) _ (inv_mem hn),hx,
      hc _ (inv_mem (show u.rate f.r ∈ L from C_mem _ _)),mul_zero,add_zero]

theorem scale_tilt (hf : u.free) :
    ∃ τ : u.Loc →+* PowerSeries u.Loc, (∀ x, PowerSeries.constantCoeff (τ x) = x) ∧
      (∀ a, τ (baseMap u a) = PowerSeries.C (baseMap u a)) ∧
      τ f.tick = PowerSeries.C f.tick ∧
      τ (param u) = PowerSeries.C (param u) ∧
      τ (f.localData 4) = PowerSeries.C (f.localData 4) * (1+PowerSeries.X) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let := u.finite_pole
  obtain ⟨d,hd,hc,ht,hx⟩ := f.base_partial hf
  obtain ⟨a,ha,hh⟩ := generator (F := u.baseE) (z := u.poleE)
  obtain ⟨D,hD,hb,hp,hbound⟩ := u.at_pole.extend_bound hd ha u.baseE.zero_mem
  rw [hh] at hD hbound
  rw [zero_mul] at hp
  let p : Partial u.restricted := ⟨D,fun x y => hD.add x (by trivial) y (by trivial),
    fun x y => hD.mul x (by trivial) y (by trivial),fun x => hbound x (by trivial),
    fun n hn => u.at_pole.base _ (u.baseE.natCast_mem n) (Nat.cast_ne_zero.mpr hn)⟩
  refine ⟨p.expand,p.initial,fun a => p.fixed _ ((hb _ (show (baseMap u a:u.E) ∈ u.baseE
    from C_mem _ _)).trans (hc a)),p.fixed _ ((hb _ (show (f.tick:u.E) ∈ u.baseE from
      (u.clock_fields f.r).1)).trans ht),p.fixed _ ?_,p.eigen _ ?_⟩
  · change D u.poleE⁻¹ = 0
    rw [hD.inv (by trivial) u.at_pole.ne,hp,neg_zero,zero_mul]
  have hm : (f.localData 4:u.E) ∈ u.baseE := by
    change u.germ (f.localData 4) ∈ u.F
    rw [f.data_map,f.data_X]
    exact div_mem (u.fixed_base hf) (C_mem _ _)
  exact (hb _ hm).trans hx

end QS.ClockExclusion.Site.Fibre
