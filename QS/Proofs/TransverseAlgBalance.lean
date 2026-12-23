module

public import QS.Proofs.TransverseAlgEqual
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Residual C at a signed pole with bounded p/X. Use D/X in the residue, y=p/X, r=H/K, w=Dp/(pX),
l=j S/(pK), b=(I²−j b₀)/K where b₀ is the fixed profile coefficient. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Equal

def row (E : F → F) (y r w l b d : F) :=
  let g := r-1/4
  let R := (1-y)/4
  let R₁ := E R + (2*y-1)*R
  let T₂ := E w + (w+1)*w
  let S₁ := E l + (2*y-2+w)*l
  let S₂ := E S₁ + (2*y-1+w)*S₁
  (-8)*y*R + 6*R₁ - 2*R*w - 2*g*T₂ - S₂ +
    (2*y^2 + 5*y*w/2 - T₂/4) - w/4 - 3*b*w/2 - 7*g*w/2 - 11*y/2 +
    2*b*y - 2*g*y - 5*R - 5*S₁/2 + 3*d/4 - 5*b/2 - 5*g/2 - 5*l/2

structure Balance (E : F → F) (y r w l b d : F) : Prop where
  der : IsRealDeriv E
  k : r ≠ 0
  g : 4*r-1 ≠ 0
  coeff : E d = 0
  db : E b = 2*(1-y)*b
  dr : E r = 2*(1-y)*r
  dy : E y = y*(w-1)
  polar : (r-1/4)*w = (1-y)/4 + y*l
  q : d-3+4*(b-r)*y = 0
  moving : d ≠ 3 → y ≠ 1
  triple : d = 3 → b = r ∧ l = -2*r-9/4
  c : row E y r w l b d = 0

variable {E : F → F} {y r w l b d : F}

set_option maxHeartbeats 800000 in -- substitute the two residues and their Euler derivatives
theorem first_row (h : IsRealDeriv E) (ny : y ≠ 0)
    (hr : E r = 2*(1-y)*r) (hy : E y = 2*(y-1)*y) :
    row E y r (2*y-1) (2*r-r/y-1/4) (r-(d-3)/(4*y)) d =
    (28*r+16*r*y^2-128*r*y^3+d+4*d*y-3-11*y-28*y^2+48*y^3)/(4*y) := by
  simp only [row,h.add,h.sub,h.mul,h.div ny,h.div_ofNat,h.sq,h.ofNat,h.one,h.zero,h.neg,
    h.div (pow_ne_zero 2 ny),hr,hy]
  field_simp
  ring

set_option maxHeartbeats 1400000 in -- the exceptional branch has a double pole in 4r-1
theorem second_row (h : IsRealDeriv E) (ng : 4*r-1 ≠ 0)
    (hr : E r = 2*(1-y)*r) (hy : E y = y*(-2*y+(1-12*y)/(4*r-1)-1)) :
    row E y r (-2*y+(1-12*y)/(4*r-1)) (-2*r-9/4) r 3 =
    -(64*r^2+60*r-9-1664*r*y+516*y-2640*y^2)/(4*(4*r-1)^2) := by
  simp only [row,h.add,h.sub,h.mul,h.div ng,h.div_ofNat,h.sq,h.ofNat,h.one,h.zero,h.neg,hr,hy]
  field_simp
  ring

theorem Balance.first (s : Balance E y r w l b d) (hd : d ≠ 3) : False := by
  have ny : y ≠ 0 := by
    intro z
    exact hd (by have t := s.q; rw [z,mul_zero,add_zero] at t; exact sub_eq_zero.mp t)
  have nb : b-r ≠ 0 := by
    intro z
    exact hd (by have t := s.q; rw [z,mul_zero,zero_mul,add_zero] at t; exact sub_eq_zero.mp t)
  have h := s.der
  have q := congrArg E s.q
  simp only [h.add,h.sub,h.mul,h.ofNat,h.zero,s.db,s.dr,s.coeff] at q
  have e : E y = 2*(y-1)*y := by
    apply mul_left_cancel₀ nb
    linear_combination q/4
  have f : w = 2*y-1 := by
    apply mul_left_cancel₀ ny
    linear_combination e-s.dy
  have t : l = 2*r-r/y-1/4 := by
    have p := s.polar
    rw [f] at p
    apply mul_left_cancel₀ ny
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ ny]
    linear_combination -p
  have a : b = r-(d-3)/(4*y) := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (4:F) ≠ 0) ny)
    rw [mul_sub,mul_div_cancel₀ _ (mul_ne_zero (by norm_num : (4:F) ≠ 0) ny)]
    linear_combination s.q
  have c := s.c
  rw [f,t,a,first_row h ny s.dr e] at c
  refine ordinary h (r := r) ?_ ny s.coeff ?_ ((div_eq_zero_iff.mp c).resolve_right
    (mul_ne_zero (by norm_num) ny))
  · rw [s.dr]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (s.moving hd).symm)) s.k
  · rw [h.mul,s.dr,e]
    ring

theorem Balance.excludes (s : Balance E y r w l b d) : False := by
  by_cases hd : d = 3
  · obtain ⟨a,t⟩ := s.triple hd
    have h := s.der
    have f : w = -2*y+(1-12*y)/(4*r-1) := by
      have p := s.polar
      rw [t] at p
      apply mul_left_cancel₀ s.g
      rw [mul_add,mul_div_cancel₀ _ s.g]
      linear_combination 4*p
    have hy := s.dy
    rw [f] at hy
    have c := s.c
    rw [hd,f,t,a,second_row h s.g s.dr hy] at c
    have l := neg_eq_zero.mp ((div_eq_zero_iff.mp c).resolve_right
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 s.g)))
    have e : (4*r-1)*E y = y*(2-4*r-(8*r+10)*y) := by
      rw [hy]
      field_simp [s.g]
      ring
    refine exceptional h ?_ (by rw [s.dr]; ring) e l
    intro nr
    have yy := (mul_eq_zero.mp ((mul_eq_zero.mp (s.dr.symm.trans nr)).resolve_right
      s.k)).resolve_left two_ne_zero
    have eq := (sub_eq_zero.mp yy).symm
    rw [eq,h.one] at e
    rw [eq] at l
    rw [show r = -2/3 by linear_combination e/12] at l
    norm_num at l
  · exact s.first hd

end Equal

end

end QS.RankTransverse.V
