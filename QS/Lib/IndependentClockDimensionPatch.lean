module

public import QS.Lib.IndependentClockDimensionNormalIdeal
public import QS.Lib.IndependentClockDimensionAngular

/-! The small ideals on the tilt chart. The extra generator w
omits the constant profile factor. This allows that factor to
vanish without a case split. -/

@[expose] public section

namespace QS.IndependentClock.Horizon

open ActiveClock ActiveClock.Polar

variable {K : Type*} [Field K] {R : Subring K} {V : ValuationSubring K}
  {x : ℕ → K} {r : K} {D : Derivation ℤ K K}

structure Locus (D : Derivation ℤ K K) (x : ℕ → K) (V : ValuationSubring K) : Prop where
  orbit : Orbit x D
  constants : ∀ t, D t = 0 → t ∈ V
  tilt : x 4 ≠ 0
  ratio : u x-1 ∈ V.nonunits
  inverse : (x 0)⁻¹ ∈ V.nonunits
  high : x 0^2*c x ∈ V.nonunits
  zero : x 19 ∈ V.nonunits
  first : x 20 ∈ V
  second : x 21 ∈ V
  last : x 22 ∈ V

def w (x : ℕ → K) := x 0^2*c x*y x

def compactCoords (x : ℕ → K) :=
  [u x,v x,a x,Slice.ratio x 4 41,Slice.second x 4,c x,y x,w x,
    (x 0)⁻¹,x 19,x 20,x 21,x 22,(u x)⁻¹,(1+4*u x)⁻¹]

noncomputable section

def ideal (R : Subring K) (l : List K) := Ideal.span {z : R | z.val ∈ l}

/-- Normal ideal of the moving H1 curve, with the phase and inverse
curvature still free. -/
def normal (R : Subring K) (x : ℕ → K) := ideal R (w x :: normals x)

/-- All these coordinates vanish at the chosen point. -/
def center (R : Subring K) (x : ℕ → K) :=
  normal R x ⊔ ideal R [u x-1,(x 0)⁻¹,x 19]

/-- Terms negligible relative to the largest normal coordinate. -/
def errors (R : Subring K) (x : ℕ → K) :=
  center R x*normal R x ⊔ ideal R [c x,w x]

structure Patch (D : Derivation ℤ K K) (x : ℕ → K) (V : ValuationSubring K)
    (R : Subring K) (δ : Derivation ℤ R R) (t : R) : Prop where
  bounded : R ≤ V.toSubring
  fixed : ∀ z, D z = 0 → z ∈ R
  coords : ∀ z ∈ compactCoords x, z ∈ R
  deriv : ∀ z : R, (δ z).val = c x*D z.val
  number : ∀ n : ℕ, n ≠ 0 → IsUnit (n:R)
  stable : Section.Stable δ (normal R x)
  section_eq : t.val = u x-1
  transverse : IsUnit (δ t)

namespace Direction

variable (p : Locus D x V) (l : Direction V x r)
include p l

theorem w_small : w x/r ∈ V.nonunits := by
  rw [w,mul_div_assoc,mul_comm]
  exact Lift.mul_small (l.scale.bounded _ (by simp [normals])) p.high

theorem bound (h : R ≤ V.toSubring) : normal R x ≤ Bounds.bounded h r := by
  apply Ideal.span_le.mpr
  intro z hz
  change z.val ∈ w x :: normals x at hz
  rcases List.mem_cons.mp hz with hw|hn
  · change z.val/r ∈ V
    rw [hw];exact ValuationSubring.nonunits_le (l.w_small p)
  exact l.scale.bounded _ hn

theorem vanish (h : R ≤ V.toSubring) : center R x ≤ Bounds.small h 1 := by
  refine sup_le (Bounds.lower l.small (l.bound p h) l.scale.nz) (Ideal.span_le.mpr ?_)
  intro z hz
  change z.val ∈ [u x-1,(x 0)⁻¹,x 19] at hz
  change z.val/1 ∈ V.nonunits
  rw [div_one]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with he|he|he
  · rw [he];exact p.ratio
  · rw [he];exact p.inverse
  rw [he];exact p.zero

theorem error (h : R ≤ V.toSubring) : errors R x ≤ Bounds.small h r := by
  refine sup_le ?_ (Ideal.span_le.mpr ?_)
  · simpa only [one_mul] using Bounds.product (l.vanish p h) (l.bound p h)
  intro z hz
  change z.val ∈ [c x,w x] at hz
  change z.val/r ∈ V.nonunits
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with he|he
  · rw [he];exact l.thin
  rw [he];exact l.w_small p

theorem first (h : R ≤ V.toSubring) (hy : y x/r ∈ V.nonunits) :
    errors R x ⊔ ideal R [y x] ≤ Bounds.small h r := by
  refine sup_le (l.error p h) (Ideal.span_le.mpr ?_)
  intro z hz
  change z.val ∈ [y x] at hz
  change z.val/r ∈ V.nonunits
  rw [List.mem_singleton.mp hz];exact hy

theorem second (h : R ≤ V.toSubring) : errors R x*normal R x ≤ Bounds.small h (r^2) := by
  rw [sq]
  exact Bounds.product (l.error p h) (l.bound p h)

end Direction
end
end QS.IndependentClock.Horizon
