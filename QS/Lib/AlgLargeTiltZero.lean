module

public import QS.Lib.AlgLargeTiltFrame

/-! Extra precision on the moving y-axis when d=0. One needs just
the linear corrections and a degree bound on the quadratic terms.
The coefficients in the latter need not be tabulated. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

namespace Frame

def normal (p : Frame A) (w : A) := Ideal.span ({p.u,p.v,p.a,p.b,p.s,p.c,w} : Set A)

def basic (p : Frame A) : Set A :=
  {p.u,p.v,p.c,p.y*p.u,p.y*p.v,p.y*p.c,p.l*p.c}

def slots (p : Frame A) : Set A := insert p.a (insert p.b (insert p.s p.basic))

/-- The factor on which a correction carries either c or ℓy. -/
def offSlots (p : Frame A) (S : Set A) : Set A :=
  {p.c,p.y*p.c,p.l*p.c} ∪ (fun z => p.l*p.y*z) '' S

def off (p : Frame A) (w : A) :=
  Ideal.span {p.c} * p.normal w ⊔ Ideal.span {p.l} * p.normal w^2

/-- A module over the slow parameter ℓy. -/
inductive Span (p : Frame A) (S : Set A) : A → Prop
  | of {x} : x ∈ S → Span p S x
  | zero : Span p S 0
  | mul {x} : Span p S x → Span p S (p.l*p.y*x)
  | scale {x} (z : ℂ) : Span p S x → Span p S (algebraMap ℂ A z*x)
  | add {x y} : Span p S x → Span p S y → Span p S (x+y)

/-- The quadratic correction vanishes to first order on the section.
Terms in c times two normals and ℓ times three normals are immaterial. -/
def error (p : Frame A) (w z : A) : Prop :=
  z ∈ p.off w ∧
  ∃ q, p.Span {x | ∃ a ∈ p.slots, ∃ b ∈ p.offSlots p.slots, x = a*b} q ∧
    z-q ∈ Ideal.span {p.c} * p.normal w^2 ⊔ Ideal.span {p.l} * p.normal w^3

end Frame

/-- At d=0. Here e=I₂², f=3b₁₁, g=n b₁₁ in `ParticularAlgebraicity`. The coefficients
in δs may be arbitrary within the indicated linear span. -/
structure ZeroLaws (p : Frame A) (D : Derivation ℂ A A) (h : ℂ) (w : A) : Prop where
  rates : ∃ r : A, r-1 ∈ p.off w ∧ D p.c = -r*p.c ∧
    D p.u = (p.a-r)*p.u-p.b*p.v ∧ D p.v = (p.a-r)*p.v+p.b*p.u ∧
    D p.b = p.s-r*p.b ∧ D w = (4*p.u-4-2*p.a-r)*w
  spin : ∃ z, p.Span (p.offSlots p.basic) z ∧
    32*D p.s-p.spin 0-z ∈ p.off w
  corrections : ∃ e f g : ℂ,
    let t := p.l*p.y*(algebraMap ℂ A e*p.u+algebraMap ℂ A f*p.v)
    let k := algebraMap ℂ A g*p.c*p.y
    p.error w (8*D p.a-p.radial 0+4*t+6*k) ∧
    p.error w (p.pressure 0 (algebraMap ℂ A h) w+360*t+108*k)

def Prepared (p : Frame A) : Prop :=
  ∃ (D : Derivation ℂ p.ring p.ring) (d h : ℂ) (w : p.ring),
    System p.self D d h w ∧ (d = 0 → ZeroLaws p.self D h w)

end
end QS.LargeTilt
