module

public import QS.Lib.IndependentClockExclusionDrift
public import QS.Lib.MomentFieldValuationExtend
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.CharP.IntermediateField
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The first residue field and the induced derivative when the
speed has no pole. Restrict the valuation to the state field, where
the zero-loss estimate applies. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock TaylorField LaurentSeries MomentField IsLocalRing

noncomputable section

variable (u : Site)

theorem restricted : IsOrder (fun t : u.E => u.o t) := by
  have hn (y : u.E) (h : y ≠ 0) : (y : Ser) ≠ 0 := fun e => h (Subtype.ext e)
  exact ⟨fun x y hx hy => u.ho.mul x y (hn x hx) (hn y hy),
    fun x y hx hy h => u.ho.add x y (hn x hx) (hn y hy) (hn _ h)⟩

def localRing : ValuationSubring u.E := u.restricted.valuationSubring
abbrev Loc := ↥u.localRing
abbrev Res := ResidueField u.Loc

def germ : u.Loc →+* Ser := u.E.val.toRingHom.comp u.localRing.subtype
def red : u.Loc →+* u.Res := residue u.Loc

theorem in_ring {x : u.E} : x ∈ u.localRing ↔ OrdGe u.o x.val 0 := by
  rw [localRing,u.restricted.mem_valuationSubring]
  exact or_congr (show x = 0 ↔ x.val = 0 from ⟨fun e => by rw [e]; rfl, fun e => Subtype.ext e⟩)
    Iff.rfl

def lift (x : Ser) (hm : x ∈ u.E) (hg : OrdGe u.o x 0) : u.Loc :=
  ⟨⟨x,hm⟩,u.in_ring.mpr hg⟩

theorem lift_val (x : Ser) (hm : x ∈ u.E) (hg : OrdGe u.o x 0) :
    u.germ (u.lift x hm hg) = x := rfl

theorem red_zero (x : u.Loc) : u.red x = 0 ↔ Higher u.o (u.germ x) 0 := by
  rw [red,residue_eq_zero_iff,← ValuationSubring.coe_mem_nonunits_iff,
    ValuationSubring.mem_nonunits_iff_or,u.in_ring]
  change (x.val = 0 ∨ ¬OrdGe u.o ((x.val:Ser)⁻¹) 0) ↔ Higher u.o (x.val:Ser) 0
  by_cases hx : x.val = 0
  · simp only [hx,true_or]
    exact iff_of_true True.intro (.inl rfl)
  have hn : (x.val:Ser) ≠ 0 := fun e => hx (Subtype.ext e)
  simp [OrdGe,Higher,hx,hn,u.ho.inv hn]

theorem germ_mem (x : u.Loc) : u.germ x ∈ u.E := x.val.property
theorem germ_bound (x : u.Loc) : OrdGe u.o (u.germ x) 0 := u.in_ring.mp x.property

theorem residue_char : CharZero u.Res := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  constructor
  intro i j h
  have hz : u.red ((i:u.Loc)-j) = 0 := by rw [map_sub,map_natCast,map_natCast,h,sub_self]
  rw [u.red_zero,map_sub,map_natCast,map_natCast] at hz
  have he := u.trivial (sub_mem (natCast_mem _ i) (natCast_mem _ j)) hz
  exact_mod_cast sub_eq_zero.mp he

variable {u} (h : u.Slow) (r : Bool)

include h in
theorem Slow.reg {x : Ser} (hm : x ∈ u.E) {w : ℚ} (hb : OrdGe u.o x w) :
    OrdGe u.o (u.normalized r x) w :=
  (u.ho.ge_div (h.loss x hm w hb) (u.rate_ne r)).mono
    (by rw [u.unit (y := u.rate r) (C_mem _ _) (u.rate_ne r)]; simp)

include h in
theorem Slow.stable {x : Ser} (hm : x ∈ u.E) (hb : Higher u.o x 0) :
    Higher u.o (u.normalized r x) 0 := by
  rcases hb with he|he
  · rw [he,normalized,map_zero,zero_div]; exact .zero _ _
  exact Higher.of_ge (h.reg r hm (.of_eq rfl)) he

def Slow.diff (x : u.Loc) : u.Loc :=
  u.lift (u.normalized r (u.germ x)) (div_mem (u.regular _ (u.germ_mem x)) (C_mem _ _))
    (h.reg r (u.germ_mem x) (u.germ_bound x))

theorem Slow.diff_val (x : u.Loc) :
    u.germ (h.diff r x) = u.normalized r (u.germ x) := rfl

theorem germ_inj (u : Site) : Function.Injective u.germ :=
  fun _ _ e => Subtype.ext (Subtype.ext e)

theorem Slow.diff_sub (x y : u.Loc) : h.diff r (x-y) = h.diff r x - h.diff r y := by
  apply u.germ_inj
  simp only [h.diff_val,map_sub,normalized,sub_div]

theorem Slow.diff_add (x y : u.Loc) : h.diff r (x+y) = h.diff r x + h.diff r y := by
  apply u.germ_inj
  simp only [h.diff_val,map_add,normalized,add_div]

theorem Slow.diff_mul (x y : u.Loc) : h.diff r (x*y) = x*h.diff r y + y*h.diff r x := by
  apply u.germ_inj
  simp only [h.diff_val,map_mul,map_add,normalized,derivative_mul]
  ring

theorem Slow.diff_res {x y : u.Loc} (he : u.red x = u.red y) :
    u.red (h.diff r x) = u.red (h.diff r y) := by
  rw [← sub_eq_zero,← map_sub,← h.diff_sub,u.red_zero,h.diff_val]
  apply h.stable r (u.germ_mem _)
  rwa [← u.red_zero,map_sub,sub_eq_zero]

end
end QS.ClockExclusion.Site
