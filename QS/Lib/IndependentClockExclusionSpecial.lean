module

public import QS.Lib.IndependentClockExclusionLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The second specialization. Work with the graph of the residue
map so that operations are stated only on bounded values. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField IsLocalRing

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ} (v : IsOrder o)

abbrev Disk := ↥v.valuationSubring
abbrev Out := ResidueField (Disk v)
def Special (x : K) (a : Out v) :=
  ∃ t : Disk v, (t:K) = x ∧ residue (Disk v) t = a

namespace Special

variable {v} {x y : K} {a b : Out v}

theorem of_bound (v : IsOrder o) (h : OrdGe o x 0) : ∃ c, Special v x c :=
  ⟨_,⟨x,v.mem_valuationSubring.mpr h⟩,rfl,rfl⟩

theorem bound (h : Special v x a) : OrdGe o x 0 := by
  obtain ⟨t,rfl,_⟩ := h
  exact v.mem_valuationSubring.mp t.property

theorem small (t : Disk v) : residue (Disk v) t = 0 ↔ Higher o (t:K) 0 := by
  rw [residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or,v.mem_valuationSubring]
  by_cases ht : (t:K) = 0
  · exact iff_of_true (.inl ht) (.inl ht)
  simp [Higher,OrdGe,ht,v.inv ht]

theorem vanish (h : Special v x a) : a = 0 ↔ Higher o x 0 := by
  obtain ⟨t,rfl,rfl⟩ := h
  exact small t

theorem of_small (v : IsOrder o) (h : Higher o x 0) : Special v x 0 := by
  obtain ⟨a,ha⟩ := of_bound v h.ge
  rwa [← ha.vanish.mpr h]

theorem drop (h : Special v x a) (hz : x = 0) : a = 0 := h.vanish.mpr (.inl hz)

theorem add (h : Special v x a) (k : Special v y b) : Special v (x+y) (a+b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := k
  exact ⟨r+s,rfl,map_add _ _ _⟩

theorem sub (h : Special v x a) (k : Special v y b) : Special v (x-y) (a-b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := k
  exact ⟨r-s,rfl,map_sub _ _ _⟩

theorem neg (h : Special v x a) : Special v (-x) (-a) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨-r,rfl,map_neg _ _⟩

theorem mul (h : Special v x a) (k : Special v y b) : Special v (x*y) (a*b) := by
  obtain ⟨r,rfl,rfl⟩ := h
  obtain ⟨s,rfl,rfl⟩ := k
  exact ⟨r*s,rfl,map_mul _ _ _⟩

theorem pow (h : Special v x a) (n : ℕ) : Special v (x^n) (a^n) := by
  obtain ⟨r,rfl,rfl⟩ := h
  exact ⟨r^n,rfl,map_pow _ _ _⟩

theorem zero (v : IsOrder o) : Special v 0 0 := ⟨0,rfl,map_zero _⟩
theorem one (v : IsOrder o) : Special v 1 1 := ⟨1,rfl,map_one _⟩
theorem num (v : IsOrder o) (n : ℕ) [n.AtLeastTwo] :
    Special v (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨OfNat.ofNat n,map_ofNat (v.valuationSubring.subtype) _,map_ofNat _ _⟩

theorem of_one (v : IsOrder o) (h : Higher o (x-1) 0) : Special v x 1 := by
  simpa only [sub_add_cancel,zero_add] using (of_small v h).add (one v)

theorem shift (h : Special v x a) (he : Higher o (y-x) 0) : Special v y a := by
  simpa only [sub_add_cancel,zero_add] using (of_small v he).add h

end Special

def center (ι : ℂ →+* K) (hc : ∀ z, OrdGe o (ι z) 0) : ℂ →+* Out v :=
  (residue (Disk v)).comp
    (ι.codRestrict v.valuationSubring.toSubring (fun z => v.mem_valuationSubring.mpr (hc z)))

theorem center_val (ι : ℂ →+* K) (hc : ∀ z, OrdGe o (ι z) 0) (z : ℂ) :
    Special v (ι z) (center v ι hc z) :=
  ⟨⟨ι z,v.mem_valuationSubring.mpr (hc z)⟩,rfl,rfl⟩

end
end QS.ClockExclusion
