module

public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-! Choose a normal scale at a refined place. The conic relation
there forces the inverse tilt divided by that scale to be small. -/

@[expose] public section

namespace QS.IndependentClock.Lift

variable {K : Type*} [Field K] {V : ValuationSubring K} {r a b c z y t : K}

structure Largest (V : ValuationSubring K) (l : List K) (r : K) : Prop where
  nz : r ≠ 0
  mem : r ∈ l
  bounded : ∀ u ∈ l, u/r ∈ V

theorem choose (V : ValuationSubring K) (l : List K) (hc : c ∈ l) (hn : c ≠ 0) :
    ∃ r, Largest V l r := by
  classical
  obtain ⟨r,hr,h⟩ := Finset.exists_max_image l.toFinset V.valuation
    ⟨c,List.mem_toFinset.mpr hc⟩
  have h₁ (u) (hu : u ∈ l) := (V.valuation_le_iff u r).mp (h u (List.mem_toFinset.mpr hu))
  have h₂ : r ≠ 0 := by
    intro hh
    obtain ⟨x,hx⟩ := h₁ c hc
    exact hn (by rw [← hx,hh,mul_zero])
  refine ⟨r,h₂,List.mem_toFinset.mp hr,?_⟩
  intro u hu
  obtain ⟨x,hx⟩ := h₁ u hu
  rw [← hx,mul_div_cancel_right₀ _ h₂]
  exact x.property

theorem one_large (V : ValuationSubring K) : (1:K) ∉ V.nonunits := by
  rw [V.mem_nonunits_iff_or,inv_one]
  exact not_or.mpr ⟨one_ne_zero,not_not.mpr V.toSubring.one_mem⟩

theorem Largest.large {l : List K} (hr : Largest V l r)
    (h : ∀ u ∈ l, u/r ∈ V.nonunits) : False := by
  have hh := h r hr.mem
  rw [div_self hr.nz] at hh
  exact one_large V hh

theorem mul_small (ha : a ∈ V) (hb : b ∈ V.nonunits) : a*b ∈ V.nonunits := by
  let x : V := ⟨a,ha⟩
  let y : V := ⟨b,ValuationSubring.nonunits_le hb⟩
  have hy : y ∈ IsLocalRing.maximalIdeal V := ValuationSubring.coe_mem_nonunits_iff.mp hb
  exact ValuationSubring.coe_mem_nonunits_iff.mpr
    ((IsLocalRing.maximalIdeal V).mul_mem_left x hy)

theorem conic (ha : y/r ∈ V) (hb : z/r ∈ V) (ht : t ∈ V.nonunits)
    (hc : c^2 = t^2*y*z) : c/r ∈ V.nonunits := by
  have h := mul_small (V.toSubring.mul_mem ha hb) (V.nonunits.mul_mem ht ht)
  rw [show y/r*(z/r)*(t*t) = (c/r)^2 by rw [div_pow,hc];ring] at h
  by_contra hh
  rw [V.mem_nonunits_iff] at hh h
  rw [map_pow] at h
  exact (not_lt.mpr (one_le_pow₀ (le_of_not_gt hh))) h

end QS.IndependentClock.Lift
