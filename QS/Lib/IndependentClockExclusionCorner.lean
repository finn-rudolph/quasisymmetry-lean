module

public import QS.Lib.IndependentClockExclusionPolar
public import QS.Lib.IndependentClockExclusionEndpoint
public import QS.Lib.IndependentClockExclusionCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two successive limits. Represent the second valuation on unit
representatives of the first valuation ring. In dimension three the
second order must be trivial over the free tilt coordinate. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock LaurentSeries MomentField TaylorField IntermediateField

noncomputable section

variable (u : Site)

def d₀ : ℂ :=
  2-4*(u.d.profiles.b 2 0:ℂ)+2*(u.d.profiles.b 0 2:ℂ)-u.d.profiles.pp
def offset : ℂ := (u.d.profiles.b 0 2:ℂ)-u.d.profiles.b 2 0
def correction : ℂ :=
  u.N*u.d.profiles.I₂ + 3*(u.d.profiles.b 2 0:ℂ)+4*(u.d.profiles.b 1 2:ℂ)

def X (r : Bool) := u.x / c (orientation r * u.N)
def U (r : Bool) := u.p / c (orientation r * u.N)
def T := u.Y/u.k
def freeTilt (r : Bool) := ((u.X r-1)/(u.X r+1)) / u.clock r^2

def free := u.F = ActiveClock.Torsion.over (u.d.pairClockField u.s) u.x ∧
    Transcendental (IndependentClock.base u.d u.s) u.x
def unitAt (z : Ser) := z ∈ u.E ∧ z ≠ 0 ∧ u.o z = 0

/-- The second valuation, on the residue field at H=0. Only its
values on representatives of nonzero residues are used. -/
structure EndOrder (r : Bool) (ν : Ser → ℚ) : Prop where
  congr : ∀ x y, u.unitAt x → u.unitAt y → Higher u.o (x-y) 0 → ν x = ν y
  mul : ∀ x y, u.unitAt x → u.unitAt y → ν (x*y) = ν x + ν y
  add : ∀ x y, u.unitAt x → u.unitAt y → u.unitAt (x+y) → min (ν x) (ν y) ≤ ν (x+y)
  constants : ∀ z : ℂ, z ≠ 0 → ν (c z) = 0
  clock : ν (u.clock r) = 1
  moving : u.free → ∀ z ∈ adjoin ℂ {u.freeTilt r}, z ≠ 0 → ν z = 0

def vanishes (ν : Ser → ℚ) (z : Ser) :=
  z ∈ u.E ∧ OrdGe u.o z 0 ∧ (u.unitAt z → 0 < ν z)

structure EndPoint where
  rev : Bool
  ν : Ser → ℚ
  order : u.EndOrder rev ν
  speed : ℂ
  spin : ℂ
  tiltLim : u.vanishes ν (u.X rev - 1)
  rateLim : u.vanishes ν (u.U rev - c (1-speed))
  spinLim : u.vanishes ν (u.T - c spin)

theorem slow_drift (h : u.Slow) : OrdGe u.o u.v 0 := by
  rcases u.shape with e|e
  · exact Or.inl e.2
  rw [show u.v = derivative ℂ u.x from e.2.1]
  simpa only [sub_zero] using h.loss _ u.xm _ h.tilt

theorem slow_bound (h : u.Slow) (hy : OrdGe u.o u.Y (-1)) (r : Bool) :
    OrdGe u.o (u.X r) 0 ∧ OrdGe u.o (u.U r) 0 ∧ OrdGe u.o u.T 0 := by
  have hn : c (orientation r*u.N) ≠ 0 := HahnSeries.C_ne_zero (mul_ne_zero (j_ne r) u.N_ne)
  have ho := u.unit (C_mem _ _) hn
  have hp : OrdGe u.o u.p 0 := by simpa only [P,sub_add_cancel] using u.ho.ge_add h.speed h.tilt
  exact ⟨(u.ho.ge_div h.tilt hn).mono (by rw [ho]; norm_num),
    (u.ho.ge_div hp hn).mono (by rw [ho]; norm_num),
    (u.ho.ge_div hy u.kn).mono (by rw [u.ok]; norm_num)⟩

variable {u} {r : Bool} {ν : Ser → ℚ} {y z : Ser}

theorem vanishes.higher (h : u.vanishes ν y) (hn : ¬u.unitAt y) :
    Higher u.o y 0 := by
  by_cases hy : y = 0
  · exact Or.inl hy
  exact Or.inr ((h.2.1.resolve_left hy).lt_of_ne (fun he => hn ⟨h.1,hy,he.symm⟩))

theorem vanishes.add (h : u.vanishes ν y) (k : u.vanishes ν z) (e : u.EndOrder r ν) :
    u.vanishes ν (y+z) := by
  refine ⟨add_mem h.1 k.1,u.ho.ge_add h.2.1 k.2.1,fun ht => ?_⟩
  by_cases hy : u.unitAt y
  · by_cases hz : u.unitAt z
    · exact (lt_min (h.2.2 hy) (k.2.2 hz)).trans_le (e.add _ _ hy hz ht)
    rw [e.congr _ _ ht hy (by rw [add_sub_cancel_left]; exact k.higher hz)]
    exact h.2.2 hy
  have hh := h.higher hy
  by_cases hz : u.unitAt z
  · rw [e.congr _ _ ht hz (by rw [add_sub_cancel_right]; exact hh)]
    exact k.2.2 hz
  exact (ht.2.2.not_gt ((hh.add u.ho (k.higher hz)).resolve_left ht.2.1)).elim

theorem vanishes.neg (h : u.vanishes ν y) (e : u.EndOrder r ν) : u.vanishes ν (-y) := by
  refine ⟨neg_mem h.1,u.ho.ge_neg h.2.1,fun ht => ?_⟩
  have hn := neg_ne_zero.mp ht.2.1
  have hu : u.unitAt y := ⟨h.1,hn,by rw [← u.ho.neg hn]; exact ht.2.2⟩
  have hm : u.unitAt (-1) := ⟨neg_mem (one_mem _),neg_ne_zero.mpr one_ne_zero,u.ho.neg_one⟩
  have he := e.constants (-1) (by norm_num)
  rw [map_neg,map_one] at he
  rw [← neg_one_mul y,e.mul _ _ hm hu,he,zero_add]
  exact h.2.2 hu

theorem EndPoint.slopeSign (e : u.EndPoint) :
    u.vanishes e.ν (u.P/c (orientation e.rev*u.N) + c e.speed) := by
  have he : u.P/c (orientation e.rev*u.N) + c e.speed =
      (u.U e.rev - c (1-e.speed)) + -(u.X e.rev - 1) := by
    rw [map_sub,map_one]
    unfold U X P
    ring
  rw [he]
  exact e.rateLim.add (e.tiltLim.neg e.order) e.order

end
end QS.ClockExclusion.Site
