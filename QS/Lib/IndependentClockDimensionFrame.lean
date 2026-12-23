module

public import QS.Lib.IndependentClockDimensionDoublePoint
public import QS.Lib.IndependentClockDimensionRaw
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Angular normal coordinates on the full polar orbit. The scaled
derivation is eD, with e = 1/p. Divide five small coordinates by r. -/

@[expose] public section

namespace QS.IndependentClock.Pole.Double

open ActiveClock ActiveClock.Polar Direction

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {x : ℕ → K} {e t b r A L C X E : K}

structure Frame (x : ℕ → K) (D : Derivation ℤ K K) (e t b r A L C X E : K) : Prop where
  orbit : Orbit x D
  inv : e*x 5 = 1
  teq : e*x 12 = t
  beq : e*x 41 = b
  a : e*x 40 = r*A
  l : e^2*x 42+2*b = r*L
  c : angle t b = r*C
  xeq : e*x 4 = r*X
  ee : e = r*E
  pivot : Pivot A L C X E

def Ground (x : ℕ → K) (y : K) :=
  ∃ j ∈ fixedState, j ≠ 5 ∧ j ≠ 12 ∧ j ≠ 43 ∧ j ≠ 4 ∧ y = x j

def Generators (x : ℕ → K) (t b r A L C X E : K) : Set K :=
  {u | u = t ∨ u = b ∨ u = r ∨ u = A ∨ u = L ∨ u = C ∨ u = X ∨ u = E ∨
    u = x 5^2*x 43 ∨ u = (2:K)⁻¹ ∨ Ground x u}

structure Given (R : Subring K) (x : ℕ → K) (t b r A L C X E : K) : Prop where
  inside : Inside R t b r A L C X E (x 1^2*x 2) (x 35)
  g : x 5^2*x 43 ∈ R
  half : (2:K)⁻¹ ∈ R
  fixed : ∀ j ∈ fixedState, j ≠ 5 → j ≠ 12 → j ≠ 43 → j ≠ 4 → x j ∈ R

theorem given (h : Generators x t b r A L C X E ⊆ R) : Given R x t b r A L C X E := by
  have hf (j : ℕ) (hj : j ∈ fixedState) (hp : j ≠ 5) (hy : j ≠ 12) (hz : j ≠ 43)
      (hx : j ≠ 4) : x j ∈ R := by
    apply h
    unfold Generators
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (Or.inr ⟨j,hj,hp,hy,hz,hx,rfl⟩)))))))))
  have hk := hf 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hn := hf 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have hi := hf 35 (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,R.mul_mem (pow_mem hk 2) hn,hi⟩,?_,?_,hf⟩ <;>
    apply h <;> simp [Generators]

namespace Frame

variable (h : Frame x D e t b r A L C X E) (m : Given R x t b r A L C X E)
include h

theorem nz : r ≠ 0 := by
  have hh := h.inv
  rw [h.ee] at hh
  exact left_ne_zero_of_mul (left_ne_zero_of_mul (hh.symm ▸ one_ne_zero))

theorem de : D e = t*b-r*A := by
  have hh := congrArg D h.inv
  rw [Derivation.map_one_eq_zero,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.orbit.dp] at hh
  rw [← h.teq,← h.beq,← h.a]
  linear_combination e*hh-(D e+e*x 40)*h.inv

theorem dt : e*D t = (1+t^2)*b := by
  rw [← h.teq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.dy,
    ← h.a,← h.teq,← h.beq]
  linear_combination e*x 41*h.inv

theorem da : e*D (r*A) = e^2*x 44-3*(r*A)^2+t*b*(r*A) := by
  rw [← h.a,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.da,← h.a]
  ring

theorem db : e*D b = e^2*x 42+(t*b-r*A)*b := by
  rw [← h.beq,Derivation.leibniz,smul_eq_mul,smul_eq_mul,h.de,h.orbit.dw,← h.beq]
  ring

theorem ds : e*D (e^2*x 42) = e^3*x 45+(-6*(r*A)+2*t*b)*(e^2*x 42) := by
  simp only [_root_.sq,Derivation.leibniz,smul_eq_mul,h.de,h.orbit.dh,← h.a]
  ring

include m

theorem start : ∃ e' r' E' : R, e'.val = e ∧ r'.val = r ∧ E'.val = E ∧
    Start e' r' E' x := by
  have he : e ∈ R := h.ee.symm ▸ R.mul_mem m.inside.r m.inside.e
  refine ⟨⟨e,he⟩,⟨r,m.inside.r⟩,⟨E,m.inside.e⟩,rfl,rfl,rfl,Subtype.ext h.ee,
    ⟨⟨_,m.inside.x⟩,h.xeq⟩,h.inv,m.fixed,h.teq.symm ▸ m.inside.t,?_,h.beq.symm ▸ m.inside.b,?_,m.g⟩
  · exact h.a.symm ▸ R.mul_mem m.inside.r m.inside.a
  change e^2*x 42 ∈ R
  rw [eq_sub_of_add_eq h.l]
  exact R.sub_mem (R.mul_mem m.inside.r m.inside.l) (R.mul_mem (ofNat_mem R 2) m.inside.b)

theorem rows : Raw R (e • D) r t b (r*A) (r*L) X (E*(x 1^2*x 2)) (E*x 35) := by
  obtain ⟨e',r',E',he,hr,hE,hs⟩ := h.start m
  obtain ⟨w,hw⟩ := hs.point h.orbit
  let y := adjust E' w
  have hi : Formula.Input r' y := hw.expansions h.orbit hs.inv hs.fact
  have ht : (y 12).val = t := by
    rw [hw.coord 12 (by decide) (by decide) (by decide) (by decide),he,
      show up 12 = 1 by decide,pow_one,h.teq]
  have hb : (y 41).val = b := by
    rw [hw.coord 41 (by decide) (by decide) (by decide) (by decide),he,
      show up 41 = 1 by decide,pow_one,h.beq]
  have ha : (y 40).val = r*A := by
    rw [hw.coord 40 (by decide) (by decide) (by decide) (by decide),he,
      show up 40 = 1 by decide,pow_one,h.a]
  have hk : (y 1).val = x 1 := hw.plain 1 (by decide) (by decide) (by decide)
    (by decide) (by decide)
  have hv : (y 42).val = e^2*x 42 := by
    rw [hw.coord 42 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hl : (y 44).val = e^2*x 44 := by
    rw [hw.coord 44 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hg : (y 45).val = e^3*x 45 := by
    rw [hw.coord 45 (by decide) (by decide) (by decide) (by decide),he]; rfl
  have hx : (y 4).val = X := by
    have hu := hw 4 (by decide)
    simp [Relation,up,down,tag,grade,he,hr,h.xeq] at hu
    simp only [y,adjust,show other 4 = 0 by decide,pow_zero,one_mul]
    exact (hu.resolve_right h.nz).symm
  have hn : (y 2).val = E*x 2 := by
    have hu := hw 2 (by decide)
    simp [Relation,up,down,tag,grade] at hu
    simp [y,adjust,other,hE,← hu]
  have hj : (y 35).val = E*x 35 := by
    have hu := hw 35 (by decide)
    simp [Relation,up,down,tag,grade] at hu
    simp [y,adjust,other,hE,← hu]
  have hh := raw (D := e • D) hi (by rw [ha,ht,hb,hl]; exact h.da)
    (by rw [hb,hv,ht,ha]; exact h.db) (by rw [hv,hg,ha,ht,hb]; exact h.ds)
  rw [hr,ht,hb,ha,hv,h.l,hx,hk,hn,hj,mul_left_comm (x 1^2) E] at hh
  exact hh

end Frame
end QS.IndependentClock.Pole.Double
