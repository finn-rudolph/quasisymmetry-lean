module

public import QS.Lib.IndependentClockExpansionInitial
public import QS.Lib.IndependentClockExpansionTilt
public import QS.Lib.IndependentClockExpansionRiccati
import Mathlib.Tactic.Ring

/-! A family of substitutions parameterized by the additive tilt
displacement X·v. The input of the binomial series is X·v/X₀. -/

@[expose] public section

namespace QS.ClockExclusion.Site.Fibre.Watch.Pair

open ActiveClock Expansion PowerSeries

noncomputable section

variable {u : Site} {f : u.Fibre} {p : f.Watch} {M : Type} [Field M] (a : p.Pair M)

structure Family (a : p.Pair M) where
  φ : World M → u.Loc →+* World M
  initial : ∀ v x, constantCoeff (φ v x) = Polynomial.C (a.ψ (u.red x))
  param : ∀ v, φ v (Fibre.param u) = PowerSeries.X^a.e
  tick : ∀ v, φ v f.tick = Expansion.embed (HahnSeries.single (a.b:ℤ) 1)
  scalar : ∀ v c, φ v (baseMap u c) = Expansion.embed (HahnSeries.C (a.j (p.ι c)))
  tilt : ∀ v, φ v (f.localData 4) = Expansion.embed (a.ψ f.x) + PowerSeries.X*v
  varies : ∀ x, Varies (fun v => φ v x)

theorem family (hf : u.free) : Nonempty a.Family := by
  have hn : a.ψ f.x ≠ 0 := by
    obtain ⟨s,hs,hh⟩ := a.regular _ _ p.tilt
    rw [hs]
    intro h
    have hz := HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := M) (h.trans
      (map_zero (HahnSeries.ofPowerSeries ℤ M)).symm)
    simp [hz] at hh
  obtain ⟨τ,h₀,hc,ht,hp,hx⟩ := f.scale_tilt hf
  let c := Expansion.embed ((a.ψ f.x)⁻¹)
  let W := fun v : World M => c*(PowerSeries.X*v)
  have hw (v) : constantCoeff (W v) = 0 := by simp [W]
  choose g hg using fun v => evaluate a.startMap (W v) (hw v)
  let φ := fun v => (g v).comp τ
  refine ⟨⟨φ,?_,?_,?_,?_,?_,?_⟩⟩
  · intro v x
    rw [show φ v x = g v (τ x) from rfl,initial_eval _ _ (hg v).2
      (by rw [(hg v).1,hw]),h₀,a.initial_map]
  · intro v
    rw [show φ v _ = g v (τ (Fibre.param u)) from rfl,hp,(hg v).2,a.param_map]
  · intro v
    rw [show φ v _ = g v (τ f.tick) from rfl,ht,(hg v).2,a.clock_map]
  · intro v z
    rw [show φ v _ = g v (τ (baseMap u z)) from rfl,hc,(hg v).2,a.scalar_map]
  · intro v
    have hu : Expansion.embed (a.ψ f.x)*c = 1 := by
      unfold c Expansion.embed
      rw [← map_mul,← map_mul,mul_inv_cancel₀ hn,map_one,map_one]
    rw [show φ v _ = g v (τ (f.localData 4)) from rfl,hx,map_mul,(hg v).2,
      a.tilt_map hf,map_add,map_one,(hg v).1,mul_add,mul_one]
    unfold W
    rw [← mul_assoc,hu,one_mul]
  · intro x n v w hw'
    apply causal (g v) (g w) (fun z => ((hg v).2 z).trans ((hg w).2 z).symm)
      (X_dvd_iff.mpr (by rw [(hg v).1,hw])) (n+1) _ (τ x)
    rw [(hg v).1,(hg w).1]
    unfold W
    rw [← mul_sub]
    exact dvd_mul_of_dvd_right (variable_varies n _ _ hw') _

end
end QS.ClockExclusion.Site.Fibre.Watch.Pair
