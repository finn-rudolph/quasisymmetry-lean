module

public import QS.Proofs.TransverseAlgModes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The identity G S = (E G)²/4 + B² kills all the speed modes. G is the squared norm, S the
squared Euler speed, B the signed area. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Tilt

variable {E : F → F}

/-- The input equations are the leading terms of Q,C,M, respectively. -/
structure Principal (E : F → F) (G B S P : F) : Prop where
  rate : E P = 2*P
  radial : 4*E (E G) - 2*E G = 12*P
  angular : 2*E (E B) - 11*E B + 14*B = 0
  speed : 2*E (E S) - 13*E S + 21*S = 15/2*(E (E G)-2*E G)
  norm : G*S = (E G)^2/4 + B^2

/-- Separate three coefficients of the norm identity, of exponents 1, 4, 7. -/
theorem select_modes (d : IsRealDeriv E) {H L P U V Y Z : F}
    (h : Mode E 0 H) (l : Mode E 1 L) (p : Mode E 4 P)
    (u : Mode E 6 U) (v : Mode E 7 V) (y : Mode E 4 Y) (z : Mode E 7 Z)
    (n : (H+L+P)*(-3*L/8+U+V) = (L/2+2*P)^2/4 + (Y+Z)^2) :
    L = 0 ∧ Z = 0 ∧ P^2 + Y^2 = 0 := by
  have uv := l.mul d u
  have py := (p.sq d).add d (y.sq d)
  have hL : L^2 = 0 := by
    refine separate d (l.sq d) (Sum.cons ((h.mul d l).scale d (6/7))
      (.cons ((l.mul d p).scale d 2)
      (.cons ((h.mul d u).scale d (-16/7))
      (.cons (((h.mul d v).add d uv).scale d (-16/7))
      (.cons (((l.mul d v).sub d py).scale d (-16/7))
      (.cons ((p.mul d u).scale d (-16/7))
      (.cons (((p.mul d v).sub d ((y.mul d z).scale d 2)).scale d (-16/7))
      (.cons ((z.sq d).scale d (16/7)) .nil)))))))) (by decide) ?_
    push_cast
    linear_combination -16/7*n
  have hl : L = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hL
  subst L
  have hZ : Z^2 = 0 := by
    refine separate d (z.sq d) (Sum.cons ((h.mul d u).scale d (-1))
      (.cons ((h.mul d v).scale d (-1))
      (.cons ((p.sq d).add d (y.sq d))
      (.cons ((p.mul d u).scale d (-1))
      (.cons (((y.mul d z).scale d 2).sub d (p.mul d v)) .nil))))) (by decide) ?_
    push_cast
    linear_combination -n
  have hz : Z = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hZ
  subst Z
  refine ⟨rfl,rfl,?_⟩
  refine separate d ((p.sq d).add d (y.sq d)) (Sum.cons ((h.mul d u).scale d (-1))
    (.cons ((h.mul d v).scale d (-1))
    (.cons ((p.mul d u).scale d (-1))
    (.cons ((p.mul d v).scale d (-1)) .nil)))) (by decide) ?_
  push_cast
  linear_combination -n

theorem Principal.project (d : IsRealDeriv E) {G B S P : F}
    (a : Principal E G B S P) (hg : G ≠ 0) :
    E G = 2*P ∧ B^2 + P^2 = 0 ∧ S = 0 := by
  let L := 2*E G - 4*P
  let H := G-L-P
  let U := 7*(S + 3*L/8) - 2*(E S + 3*L/16)
  let V := (S + 3*L/8) - U
  let Y := (7*B - 2*E B)/3
  let Z := B-Y
  have el : E L = L/2 := by
    simp only [L,d.sub,d.mul,d.ofNat]
    linear_combination a.radial/2 - 4*a.rate
  have h : Mode E 0 H := by
    simp only [Mode,H,d.sub,el,a.rate,Nat.cast_zero]
    unfold L
    ring
  have l : Mode E 1 L := by simp only [Mode,el,Nat.cast_one]; ring
  have p : Mode E 4 P := by simp only [Mode,a.rate,Nat.cast_ofNat]; ring
  have u : Mode E 6 U := by
    simp only [Mode,U,d.sub,d.add,d.div_ofNat,d.mul,d.ofNat,el,Nat.cast_ofNat]
    unfold L
    linear_combination -2*a.speed - 15/4*a.radial
  have v : Mode E 7 V := by
    have e : 2 * E U = 6*U := by simpa [Mode] using u
    simp only [Mode,V,d.sub,d.add,d.div_ofNat,d.mul,d.ofNat,el,Nat.cast_ofNat]
    linear_combination (norm := (unfold U; ring1)) -e
  have y : Mode E 4 Y := by
    simp only [Mode,Y,d.div_ofNat,d.sub,d.mul,d.ofNat,Nat.cast_ofNat]
    linear_combination -2/3*a.angular
  have z : Mode E 7 Z := by
    have e : 2 * E Y = 4*Y := by simpa [Mode] using y
    simp only [Mode,Z,d.sub,Nat.cast_ofNat]
    linear_combination (norm := (unfold Y; ring1)) -e
  have n : (H+L+P)*(-3*L/8+U+V) = (L/2+2*P)^2/4 + (Y+Z)^2 := by
    unfold H V Z L
    linear_combination a.norm
  obtain ⟨e,f,g⟩ := select_modes d h l p u v y z n
  have eg : E G = 2*P := by unfold L at e; linear_combination e/2
  have eb : B^2 + P^2 = 0 := by
    rw [show B = Y from sub_eq_zero.mp f,add_comm,g]
  refine ⟨eg,eb,(mul_eq_zero.mp ?_).resolve_left hg⟩
  rw [a.norm,eg]
  linear_combination eb

end Tilt

end

end QS.RankTransverse.V
