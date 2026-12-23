module

public import QS.Lib.IndependentClockDimensionTangent
public import QS.Lib.IndependentClockDimensionSection
import Mathlib.Tactic.Ring

/-! Compare two normal orders at the specialized point. Membership
on a transverse section is enough. The section parameter can vanish
much more slowly than the normal size. -/

@[expose] public section

namespace QS.IndependentClock.Horizon

variable {K : Type*} [Field K] {R : Subring K} {V : ValuationSubring K}
  {t : R} {δ : Derivation ℤ R R} {r s z : K} {I J : Ideal R}

namespace Bounds

noncomputable def bounded (h : R ≤ V.toSubring) (r : K) : Ideal R where
  carrier := {x | x.val/r ∈ V}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a.val+b.val)/r ∈ V
    rw [add_div];exact V.toSubring.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change a.val*b.val/r ∈ V
    rw [mul_div_assoc];exact V.toSubring.mul_mem (h a.property) hb

noncomputable def small (h : R ≤ V.toSubring) (r : K) : Ideal R where
  carrier := {x | x.val/r ∈ V.nonunits}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change (a.val+b.val)/r ∈ V.nonunits
    rw [add_div];exact V.nonunits.add_mem ha hb
  smul_mem' := by
    intro a b hb
    change a.val*b.val/r ∈ V.nonunits
    rw [mul_div_assoc];exact Lift.mul_small (h a.property) hb

variable {h : R ≤ V.toSubring}

theorem product (hi : I ≤ small h r) (hj : J ≤ bounded h s) :
    I*J ≤ small h (r*s) := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change a.val*b.val/(r*s) ∈ V.nonunits
  rw [← div_mul_div_comm,mul_comm]
  exact Lift.mul_small (hj hb) (hi ha)

theorem square (hi : I ≤ bounded h r) : I*I ≤ bounded h (r^2) := by
  apply Ideal.mul_le.mpr
  intro a ha b hb
  change a.val*b.val/r^2 ∈ V
  rw [sq,← div_mul_div_comm]
  exact V.toSubring.mul_mem (hi ha) (hi hb)

theorem lower (hr : r ∈ V.nonunits) (hi : I ≤ bounded h r) (hn : r ≠ 0) :
    I ≤ small h 1 := by
  intro a ha
  change a.val/1 ∈ V.nonunits
  have hh := Lift.mul_small (show a.val/r ∈ V from hi ha) hr
  rw [div_mul_cancel₀ _ hn] at hh
  rw [div_one];exact hh

end Bounds

/-- A statement in the ideal I modulo an error ideal J, after
restricting to t=0. Both terms have to be of order I before restriction. -/
def OnSection (t : R) (I J : Ideal R) (z : K) :=
  ∃ a b g : R, a.val = z ∧ a ∈ I ∧ b ∈ I ∧ b ∈ J ∧ a = b+t*g

theorem OnSection.small [IsNoetherianRing R] (p : OnSection t I J z)
    (hd : IsUnit (δ t)) (hn : ∀ n : ℕ, n ≠ 0 → IsUnit (n:R))
    (hs : Section.Stable δ I) {h : R ≤ V.toSubring}
    (hi : I ≤ Bounds.bounded h r) (hj : J ≤ Bounds.small h r)
    (ht : t.val ∈ V.nonunits) : z/r ∈ V.nonunits := by
  obtain ⟨a,b,g,rfl,ha,hb,hb',he⟩ := p
  have ht' : t*g ∈ I := by
    rw [he] at ha
    simpa only [add_sub_cancel_left] using I.sub_mem ha hb
  have hg : g.val/r ∈ V := hi (Section.cancel hs hd hn ht')
  rw [he,Subring.coe_add,Subring.coe_mul,add_div,mul_div_assoc,mul_comm t.val]
  exact V.nonunits.add_mem (hj hb') (Lift.mul_small hg ht)

end QS.IndependentClock.Horizon
