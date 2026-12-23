module

public import QS.Lib.IndependentClockDimensionCompact
public import QS.Lib.ActiveClockFieldLocal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Linearization at the angular conic. Keep the equations in the
ambient field while testing closure of a subring R under derivation.
One normal coordinate equals one. Its equation controls the
logarithmic derivative of r without adjoining a new parameter. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open ActiveClock MomentField

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {t b r A L C X E n i : K}

structure First (R : Subring K) (D : Derivation ℤ K K) (t b r A L C X E n i : K) : Prop where
  conic : angle t b = r*C
  dt : D t = (1+t^2)*b
  db : D b = (-2+t*b)*b+r*(L-A*b)
  da : ∃ u ∈ R, 2*D (r*A) = r*(2*(2+t*b)*A+X+(3*t+b)*(E*n)+r*u)
  dl : ∃ u ∈ R, 2*D (r*L) = r*(4*t*b*L+b*X+(26-10*t^2-9*t*b-4*b^2)*(E*n)+r*u)
  dx : ∃ u ∈ R, D (r*X) = r*(t*b*X+2*t*(E*n)+r*u)
  de : D (r*E) = r*(t*b*E-r*(A*E))
  dn : ∃ u ∈ R, D (r*(E*n)) = r*((-2+t*b)*(E*n)+r*u)
  di : D (r*(E*i)) = r*(t*b*(E*i)-r*(A*(E*i)))
  eqn : ∃ u ∈ R, row t b A L C X (E*n) (E*i)+r*u = 0

structure Inside (R : Subring K) (t b r A L C X E n i : K) : Prop where
  t : t ∈ R
  b : b ∈ R
  r : r ∈ R
  a : A ∈ R
  l : L ∈ R
  c : C ∈ R
  x : X ∈ R
  e : E ∈ R
  n : n ∈ R
  i : i ∈ R

def Pivot (A L C X E : K) := A = 1 ∨ L = 1 ∨ C = 1 ∨ X = 1 ∨ E = 1

namespace First

variable (h : First R D t b r A L C X E n i) (m : Inside R t b r A L C X E n i)
include h

theorem dc : D (r*C) = r*(2*t*b*C+2*(b+2*t)*(L-A*b)) := by
  have d₂ : D 2 = 0 := by simpa using D.map_natCast 2
  rw [← h.conic]
  simp only [angle,map_sub,map_add,sq,Derivation.map_one_eq_zero,Derivation.leibniz,
    smul_eq_mul,d₂,h.dt,h.db]
  have hc := h.conic
  unfold angle at hc
  linear_combination 2*t*b*hc

include m

theorem deriv (hr : r ≠ 0) (hp : Pivot A L C X E) (hi : (2:K)⁻¹ ∈ R) (hn : (2:K) ≠ 0) :
    (∃ μ ∈ R, D r = r*μ) ∧ D r ∈ R ∧ D t ∈ R ∧ D b ∈ R ∧
    D A ∈ R ∧ D L ∈ R ∧ D C ∈ R ∧ D X ∈ R ∧ D E ∈ R := by
  obtain ⟨ht,hb,h₁,ha,hl,hc,hx,he,h₂,_⟩ := m
  have norm {z u : K} (hu : u ∈ R) (hz : 2*D (r*z) = r*u) :
      ∃ v ∈ R, D (r*z) = r*v := by
    refine ⟨_,R.mul_mem hi hu,?_⟩
    rw [← mul_left_comm,← hz,inv_mul_cancel_left₀ hn]
  have sa : ∃ v ∈ R, D (r*A) = r*v := by
    obtain ⟨u,hu,hu'⟩ := h.da
    refine norm ?_ hu'
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply ofNat_mem
  have sl : ∃ v ∈ R, D (r*L) = r*v := by
    obtain ⟨u,hu,hu'⟩ := h.dl
    refine norm ?_ hu'
    repeat' first | assumption | apply R.add_mem | apply R.sub_mem | apply R.mul_mem |
      apply ofNat_mem | apply pow_mem
  have sc : ∃ v ∈ R, D (r*C) = r*v := by
    refine ⟨_,?_,h.dc⟩
    repeat' first | assumption | apply R.add_mem | apply R.sub_mem | apply R.mul_mem | apply ofNat_mem
  have sx : ∃ v ∈ R, D (r*X) = r*v := by
    obtain ⟨u,hu,hu'⟩ := h.dx
    refine ⟨_,?_,hu'⟩
    repeat' first | assumption | apply R.add_mem | apply R.mul_mem | apply ofNat_mem
  have se : ∃ v ∈ R, D (r*E) = r*v :=
    ⟨_,R.sub_mem (R.mul_mem (R.mul_mem ht hb) he) (R.mul_mem h₁ (R.mul_mem ha he)),h.de⟩
  have sm : ∃ μ ∈ R, D r = r*μ := by
    rcases hp with hp|hp|hp|hp|hp
    · simpa only [hp,mul_one] using sa
    · simpa only [hp,mul_one] using sl
    · simpa only [hp,mul_one] using sc
    · simpa only [hp,mul_one] using sx
    · simpa only [hp,mul_one] using se
  obtain ⟨μ,hm,hm'⟩ := sm
  have aux {z : K} (hz : z ∈ R) (h₀ : ∃ v ∈ R, D (r*z) = r*v) : D z ∈ R := by
    obtain ⟨v,hv,hv'⟩ := h₀
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,hm'] at hv'
    rw [show D z = v-μ*z by apply mul_left_cancel₀ hr; linear_combination hv']
    exact R.sub_mem hv (R.mul_mem hm hz)
  refine ⟨⟨μ,hm,hm'⟩,hm'.symm ▸ R.mul_mem h₁ hm,?_,?_,aux ha sa,aux hl sl,aux hc sc,
    aux hx sx,aux he se⟩
  · rw [h.dt]
    exact R.mul_mem (R.add_mem R.one_mem (pow_mem ht _)) hb
  rw [h.db]
  repeat' first | assumption | apply R.add_mem | apply R.sub_mem | apply R.mul_mem |
    apply R.neg_mem | apply ofNat_mem

end First
end QS.IndependentClock.Direction
