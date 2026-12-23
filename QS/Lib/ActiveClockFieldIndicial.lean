module

public import QS.Lib.ActiveClockFieldLocal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Residue calculation ruling out a pole of Y with U tending to one.
Modulo the ideal of negligible elements, C is equal to its oscillator
term b. Its derivative determines the other oscillator term g. -/

@[expose] public section

namespace QS.ActiveClock.Torsion.Surface

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {u z e l b g : R}

def shape (u z e : R) :=
  768*u*(18*u^3*e^3 - 56*u^2*z*e^2 + 26*u*z^2*e - 5*u*e^3 - 6*z^3 - 13*z*e^2)

def quad (u z e : R) := 4*u^2*e^2 + 20*u*z*e - 24*z^2

structure Direction (D : Derivation ℤ R R) (u z e l b g : R) : Prop where
  nz : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)
  du : D u = 8*u*(e*u-z)
  dz : D z = quad u z e + l*z
  leading : b = shape u z e
  db : D b = (3*l-40*z)*b + g
  dg : D g = (4*l-48*z)*g

theorem dNum (d : Derivation ℤ R R) (n : ℕ) [n.AtLeastTwo] :
    d (OfNat.ofNat n) = 0 := d.map_natCast n

def first (u z : R) := 768*(352*u^5 - 2112*u^4*z + 1832*u^3*z^2 - 132*u^3 -
  1032*u^2*z^3 - 484*u^2*z + 240*u*z^4 - 104*u*z^2)

def second (u z : R) := 768*(5632*u^6 - 92352*u^5*z + 121760*u^4*z^2 - 5104*u^4 -
  118560*u^3*z^3 - 21424*u^3*z + 62400*u^2*z^4 - 8864*u^2*z^2 - 13440*u*z^5 + 832*u*z^3)

namespace Direction

theorem first_eq (p : Direction D u z 1 0 b g) : g = first u z := by
  have h := p.db
  rw [p.leading] at h
  unfold shape at h
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, dNum D 768, dNum D 18, dNum D 56, dNum D 26,
    dNum D 5, dNum D 6, dNum D 13, p.du,
    p.dz, Derivation.map_one_eq_zero, smul_eq_mul, nsmul_eq_mul, quad] at h
  unfold first
  linear_combination -h

theorem second_zero (p : Direction D u z 1 0 b g) : second u z = 0 := by
  have h := p.dg
  rw [p.first_eq] at h
  unfold first at h
  simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, dNum D 768, dNum D 352, dNum D 2112,
    dNum D 1832, dNum D 132, dNum D 1032, dNum D 484, dNum D 240, dNum D 104, p.du,
    p.dz, smul_eq_mul, nsmul_eq_mul, quad] at h
  unfold second
  linear_combination h

theorem bounded (p : Direction D u z 1 0 b g) (hu : ¬IsUnit (u - 1)) : False := by
  have h := p.second_zero
  have hd := congrArg D h
  unfold second at hd h
  simp only [map_zero, map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow,
    dNum D 768, dNum D 5632, dNum D 92352, dNum D 121760, dNum D 5104, dNum D 118560,
    dNum D 21424, dNum D 62400, dNum D 8864, dNum D 13440, dNum D 832, p.du, p.dz, smul_eq_mul, nsmul_eq_mul, quad] at hd
  have hu' : reduce (u-1) u = 1 := by
    have hh := reduce_self (u-1)
    rw [map_sub,map_one,sub_eq_zero] at hh
    exact hh
  have h' := congrArg (reduce (u-1)) h
  have hd' := congrArg (reduce (u-1)) hd
  simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_natCast,map_zero,map_one,hu'] at h' hd'
  have hn := p.nz (768 * 20103997698469208832048179716147200) (by decide)
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat] at hn
  have hn' := hn.map (reduce (u-1))
  rw [map_mul,map_ofNat,map_ofNat] at hn'
  apply reduce_nontrivial (e := u-1) hu
  by_contra! hne
  let := nontrivial_of_ne _ _ hne
  apply hn'.ne_zero
  -- Bézout identity for the order-zero polynomial and its derivative at u=1.
  let v := reduce (u-1) z
  linear_combination
    (-805677555399595727136915164160*v^5 + 4015803458880011650638876146400*v^4 -
      8249867786181842137344447272000*v^3 + 8885330543138063632699228465384*v^2 -
      6633159513703263823892507319216*v + 2496714405082754749479512543532)*h' +
    (-6294355901559341618257149720*v^4 + 29715576137714371576521702780*v^3 -
      57123390945940717484816153134*v^2 + 55661854666833164176102027874*v -
      53967102444686277131374669899)*hd'

theorem pole (p : Direction D u 1 0 24 b g) (hu : ¬IsUnit (u - 1)) : False := by
  have hb : b = -4608*u := by rw [p.leading, shape]; ring
  have h₁ := p.db
  rw [hb, Derivation.leibniz, map_neg, dNum, p.du] at h₁
  simp only [smul_eq_mul] at h₁
  have h₂ : g = 184320*u := by linear_combination -h₁
  have h₃ := p.dg
  rw [h₂, Derivation.leibniz, dNum, p.du] at h₃
  simp only [smul_eq_mul] at h₃
  have hn := p.nz 10321920 (by decide)
  rw [Nat.cast_ofNat] at hn
  have he : 10321920*u = 0 := by linear_combination -h₃
  have hz : u = 0 := hn.mul_right_inj.mp (by rw [he,mul_zero])
  exact hu (by rw [hz,zero_sub]; exact isUnit_one.neg)

end Direction

end QS.ActiveClock.Torsion.Surface
