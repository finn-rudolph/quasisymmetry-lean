module

public import QS.Proofs.AlgFastBranchMSpecial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The moving H1 ideal and the error ideal used before taking a fibre.
The latter must be invariant under differentiation, whereas x−1 is not. -/

@[expose] public section

namespace QS.AngularHOne

open ParticularAlg.Fast.Branch.Signed

noncomputable section

structure Frame (A : Type) where
  x : A
  t : A
  a : A
  b : A
  s : A
  y : A
  c : A
  l : A

namespace Frame

variable {A : Type} [CommRing A] [Algebra ℂ A] (p : Frame A) (D : Derivation ℂ A A)

def L := p.a-p.b*p.t
def N := p.s+2*p.a*p.b
def H := D p.a+p.L*p.a+p.a^2+p.b^2
def R := D (p.H D)+(3*p.L+p.b*p.t)*p.H D+p.b*p.N
def O := D p.N+(3*p.L+p.b*p.t)*p.N+p.b*p.H D
def rem := six p.x p.t p.a p.b (p.H D) p.N (p.R D) (p.O D)+p.y*four p.t p.a p.b p.y (p.H D)

def tilt : Ideal A :=
  Ideal.span {p.c,p.y,p.t-1,(4+p.x)*p.a+p.x,p.b-(2+p.a),p.s+2*p.b-2*p.a*(1-p.a)}

def small : Ideal A := Ideal.span {p.c,p.l*p.y,p.y*p.y}
def err := p.small*p.tilt
def reduce := Ideal.Quotient.mkₐ ℂ p.tilt
def proj := Ideal.Quotient.mkₐ ℂ p.err

theorem red_c : p.reduce p.c = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
theorem red_y : p.reduce p.y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
theorem red_t : p.reduce p.t = 1 := by
  rw [← sub_eq_zero,← map_one p.reduce,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem red_a : (4+p.reduce p.x)*p.reduce p.a+p.reduce p.x = 0 := by
  rw [← map_ofNat p.reduce 4,← map_add,← map_mul,← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem red_b : p.reduce p.b = 2+p.reduce p.a := by
  rw [← sub_eq_zero,← map_ofNat p.reduce 2,← map_add,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

theorem red_s : p.reduce p.s = -4-2*(p.reduce p.a)^2 := by
  have he : p.reduce (p.s+2*p.b-2*p.a*(1-p.a)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  rw [map_sub,map_add,map_mul,map_mul,map_mul,map_sub,map_one,map_ofNat,p.red_b] at he
  linear_combination he

theorem red_L : p.reduce p.L = -2 := by
  rw [L,map_sub,map_mul,p.red_b,p.red_t]; ring

theorem red_N : p.reduce p.N = 4*p.reduce p.a-4 := by
  simp only [N,map_add,map_mul,map_ofNat,p.red_s,p.red_b]
  ring

theorem forget {u v : A} (eq : p.proj u = p.proj v) : p.reduce u = p.reduce v := by
  rw [← sub_eq_zero,← map_sub] at eq ⊢
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((show p.err ≤ p.tilt from Ideal.mul_le_right)
    (Ideal.Quotient.eq_zero_iff_mem.mp eq))

theorem drop {u v r : A} (hr : r ∈ p.small) (he : p.reduce u = p.reduce v) :
    p.proj (r*u) = p.proj (r*v) := by
  rw [← sub_eq_zero,← map_sub,← mul_sub]
  rw [← sub_eq_zero,← map_sub] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hr (Ideal.Quotient.eq_zero_iff_mem.mp he))

theorem kill {u r : A} (hr : r ∈ p.small) (he : p.reduce u = 0) : p.proj (r*u) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_mul hr (Ideal.Quotient.eq_zero_iff_mem.mp he))

theorem small_c : p.c ∈ p.small := Ideal.subset_span (by simp)
theorem small_l : p.l*p.y ∈ p.small := Ideal.subset_span (by simp)
theorem small_y : p.y*p.y ∈ p.small := Ideal.subset_span (by simp)

theorem cc : p.proj (p.c*p.c) = 0 := p.kill p.small_c p.red_c
theorem cy : p.proj (p.c*p.y) = 0 := p.kill p.small_c p.red_y
theorem square : p.proj (p.y^2*(1-p.t^2)) = 0 := by
  rw [pow_two]
  exact p.kill p.small_y (by rw [map_sub,map_one,map_pow,p.red_t,one_pow,sub_self])

structure Flow : Prop where
  dx : p.reduce (D p.x) = (p.reduce p.x + 2)*p.reduce p.x
  dt : D p.t = p.b*(p.t^2-1)
  db : D p.b = p.s-p.L*p.b
  dy : D p.y = 2*(1-p.x-p.a)*p.y
  dc : D p.c = -p.L*p.c
  dl : D p.l = 2*(p.x-1)*p.l

structure Core : Prop extends p.Flow D where
  q : p.reduce (D p.a) = 2*p.reduce p.a*(1-p.reduce p.a)
  s : p.reduce (D p.s) = -8*(p.reduce p.a)^2*(1-p.reduce p.a)

variable {D p}

theorem Flow.accel (f : p.Flow D) {d : A}
    (hq : p.reduce (8*D p.a + qForm p.x p.t p.a p.b p.y d) = 0) :
    p.reduce (D p.a) = 2*p.reduce p.a*(1-p.reduce p.a) := by
  simp only [qForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,p.red_t,p.red_b,p.red_y] at hq
  apply (isUnit_iff_ne_zero.mpr (by norm_num : (8:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.tilt))).mul_right_inj.mp
  rw [map_ofNat]
  linear_combination hq + 4*p.red_a

theorem Flow.core (f : p.Flow D) {d : A}
    (hq : p.reduce (8*D p.a + qForm p.x p.t p.a p.b p.y d) = 0)
    (hs : p.reduce (24*D p.s + sForm p.x p.t p.a p.b p.s p.y d (D p.a)) = 0) :
    p.Core D := by
  have ha := f.accel hq
  refine ⟨f,ha,?_⟩
  apply (isUnit_iff_ne_zero.mpr (by norm_num : (24:ℂ) ≠ 0) |>.map (algebraMap ℂ (A ⧸ p.tilt))).mul_right_inj.mp
  rw [map_ofNat]
  simp only [sForm,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,p.red_t,p.red_b,
    p.red_s,p.red_y,ha] at hs
  linear_combination hs - (60*p.reduce p.x-120)*p.red_a

theorem Core.red_H (f : p.Core D) : p.reduce (p.H D) = 4+4*p.reduce p.a := by
  simp only [H,map_add,map_mul,map_pow,f.q,p.red_L,p.red_b]
  ring

private theorem stableSpan {S : Set A} (D : Derivation ℂ A A)
    (h : ∀ a ∈ S, D a ∈ Ideal.span S) : ∀ a ∈ Ideal.span S, D a ∈ Ideal.span S := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem u hu => exact h u hu
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ he hg => rw [map_add]; exact add_mem he hg
  | smul r u hu he =>
    rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem ((Ideal.span S).mul_mem_left _ he) ((Ideal.span S).mul_mem_right _ hu)

theorem Core.stable (f : p.Core D) : ∀ a ∈ p.tilt, D a ∈ p.tilt := by
  apply stableSpan
  intro a ha
  change D a ∈ p.tilt
  apply (show p.reduce (D a) = 0 → _ from Ideal.Quotient.eq_zero_iff_mem.mp)
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [map_add,map_sub,D.leibniz,D.map_one_eq_zero,show D 2 = 0 from D.map_natCast 2,
      show D 4 = 0 from D.map_natCast 4,smul_eq_mul,f.dc,f.dy,f.db,f.dt,map_mul,map_zero,map_one,
      map_ofNat,map_pow,p.red_y,p.red_c,p.red_s,p.red_b,p.red_t,p.red_L,f.q,f.s,f.dx] <;> try ring
  linear_combination (p.reduce p.x+2-2*p.reduce p.a)*p.red_a

theorem Core.stable_red (f : p.Core D) {a b : A} (h : p.reduce a = p.reduce b) :
    p.reduce (D a) = p.reduce (D b) := by
  rw [← sub_eq_zero,← map_sub] at h ⊢
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (f.stable _ (Ideal.Quotient.eq_zero_iff_mem.mp h))

theorem Core.stable_small (f : p.Core D) : ∀ a ∈ p.small, D a ∈ p.small := by
  apply stableSpan
  intro a ha
  change D a ∈ p.small
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl
  · rw [f.dc]; exact p.small.mul_mem_left _ p.small_c
  · rw [D.leibniz,smul_eq_mul,smul_eq_mul,f.dy,f.dl,
      show p.l*(2*(1-p.x-p.a)*p.y)+p.y*(2*(p.x-1)*p.l) = -2*p.a*(p.l*p.y) by ring]
    exact p.small.mul_mem_left _ p.small_l
  rw [D.leibniz,smul_eq_mul,f.dy,mul_left_comm]
  exact add_mem (p.small.mul_mem_left _ p.small_y) (p.small.mul_mem_left _ p.small_y)

theorem Core.stable_err (f : p.Core D) : ∀ a, p.proj a = 0 → p.proj (D a) = 0 := by
  intro a h
  have ha : a ∈ p.small*p.tilt := Ideal.Quotient.eq_zero_iff_mem.mp h
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  refine Submodule.mul_induction_on ha ?_ ?_
  · intro r hr s hs
    rw [D.leibniz,smul_eq_mul,smul_eq_mul,mul_comm s]
    exact add_mem (Ideal.mul_mem_mul hr (f.stable _ hs))
      (Ideal.mul_mem_mul (f.stable_small _ hr) hs)
  intro x y hx hy
  rw [map_add]; exact add_mem hx hy

end Frame
end
end QS.AngularHOne
