module

public import QS.Lib.ShellDirectionDescent
public import QS.Lib.IndependentClockDimensionProjective
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Small rational equations that separate the complement of each
family. On I we record proportionality without choosing a sign in the
coefficient field. This keeps the descent over ℚ. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open MvPolynomial

variable {F : Type*} [Field F] [CharZero F] {y : ℕ → F}

def point (y : ℕ → F) := tuple (y 4) (y 5) (y 12) (y 40) (y 41) (y 42)

private theorem times {p : Poly} {n : ℕ} (k : ℕ) [k.AtLeastTwo] (hp : Hom p n) :
    Hom (OfNat.ofNat k * p) n := by
  simpa only [map_ofNat] using hp.C_mul (OfNat.ofNat k : ℚ)

theorem Pass.vertical (h : Pass (point y) onV) : VerticalCone y := by
  have he : Hom (X 5^2+4*X 3^4) 4 := ((hom_X 5).pow 2).add (times 4 ((hom_X 3).pow 4))
  refine ⟨?_,?_,?_,?_⟩
  · simpa [point,tuple] using h (by decide) (hom_X 0) (by intro j _; simp [Direction.vertical,tuple])
  · simpa [point,tuple] using h (by decide) (hom_X 1) (by intro j _; simp [Direction.vertical,tuple])
  · simpa [point,tuple] using h (by decide) (hom_X 2) (by intro j _; simp [Direction.vertical,tuple])
  simpa [point,tuple] using h (by decide) he (by
    intro j hj
    simp [Direction.vertical,tuple]
    linear_combination 4*(sign_C hj))

theorem Pass.angular (h : Pass (point y) onA) : AngularCone y := by
  have hs : Hom (X 5+2*X 1*X 4) 2 := (hom_X 5).add ((times 2 (hom_X 1)).mul (hom_X 4))
  have he : Hom ((X 4+2*X 2)^2-2*(X 1^2+X 2^2)) 2 :=
    (((hom_X 4).add (times 2 (hom_X 2))).pow 2).sub
      (times 2 (((hom_X 1).pow 2).add ((hom_X 2).pow 2)))
  refine ⟨?_,?_,?_,?_⟩
  · simpa [point,tuple] using h (by decide) (hom_X 0) (by simp [onA,angle,tuple])
  · simpa [point,tuple] using h (by decide) (hom_X 3) (by simp [onA,angle,tuple])
  · simpa [point,tuple] using h (by decide) hs (by simp [onA,angle,tuple]; ring)
  simpa [point,tuple,sub_eq_zero] using h (by decide) he (by simp [onA,angle,tuple,conic])

/-- On I the triples (−v,b,s) and (u,a+2u,−2a²−4u²) have common
ratio j. Two norm tests and three minors suffice when (u,a) ≠ (0,0). -/
structure Proportional (y : ℕ → F) : Prop where
  rel : (y 4+4*y 5)*y 40+y 4*y 5 = 0
  nv : y 12^2+y 5^2 = 0
  nb : y 41^2+(y 40+2*y 5)^2 = 0
  vb : y 12*(y 40+2*y 5)+y 41*y 5 = 0
  vs : y 5*y 42-y 12*(2*y 40^2+4*y 5^2) = 0
  bs : (y 40+2*y 5)*y 42+y 41*(2*y 40^2+4*y 5^2) = 0

theorem Pass.proportional (h : Pass (point y) onI) : Proportional y := by
  have hx : Hom ((X 0+4*X 1)*X 3+X 0*X 1) 2 :=
    (((hom_X 0).add (times 4 (hom_X 1))).mul (hom_X 3)).add ((hom_X 0).mul (hom_X 1))
  have hu : Hom (X 3+2*X 1) 1 := (hom_X 3).add (times 2 (hom_X 1))
  have hw : Hom (2*X 3^2+4*X 1^2) 2 :=
    (times 2 ((hom_X 3).pow 2)).add (times 4 ((hom_X 1).pow 2))
  have hv : Hom (X 2^2+X 1^2) 2 := ((hom_X 2).pow 2).add ((hom_X 1).pow 2)
  have hb : Hom (X 4^2+(X 3+2*X 1)^2) 2 := ((hom_X 4).pow 2).add (hu.pow 2)
  have hvb : Hom (X 2*(X 3+2*X 1)+X 4*X 1) 2 :=
    ((hom_X 2).mul hu).add ((hom_X 4).mul (hom_X 1))
  have hvs : Hom (X 1*X 5-X 2*(2*X 3^2+4*X 1^2)) 3 :=
    ((hom_X 1).mul (hom_X 5)).sub ((hom_X 2).mul hw)
  have hbs : Hom ((X 3+2*X 1)*X 5+X 4*(2*X 3^2+4*X 1^2)) 3 :=
    (hu.mul (hom_X 5)).add ((hom_X 4).mul hw)
  constructor
  · simpa [point,tuple] using h (by decide) hx (by
      intro j _
      simp [iso,tuple]
      ring)
  · simpa [point,tuple] using h (by decide) hv (by
      intro j hj
      simp [iso,tuple]
      linear_combination (Polynomial.X*(1+4*Polynomial.X))^2*(sign_C hj))
  · simpa [point,tuple] using h (by decide) hb (by
      intro j hj
      simp [iso,tuple]
      linear_combination (-Polynomial.X+2*(Polynomial.X*(1+4*Polynomial.X)))^2*(sign_C hj))
  · simpa [point,tuple] using h (by decide) hvb (by intro j _; simp [iso,tuple]; ring)
  · simpa [point,tuple] using h (by decide) hvs (by intro j _; simp [iso,tuple]; ring)
  simpa [point,tuple] using h (by decide) hbs (by intro j _; simp [iso,tuple]; ring)

end
end QS.IndependentClock.Shell.Direction
