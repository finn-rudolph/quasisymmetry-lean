module

public import QS.Lib.IndependentClockExclusionGrowingValues
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Normalize the divergent-tilt equations by k². Both exponents
give the same equation in the retained norm G and the same formula
for G at nonzero leading spin. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField

noncomputable section

def G (u : Site) (a : ℚ) := (if a = 1 then 4*u.square else 0) + u.T^2
def largeG (a : ℚ) := (6*a^2+14*a+9)/(6*a^2+10*a)
def dValue (a : ℚ) (g : ℂ) := (4*(a:ℂ)+4+4*((a:ℂ)+4)*g)/(a:ℂ)

variable {u : Site} {a b : ℚ} {z : Ser}

theorem normalize_k (h : Higher u.o z (-2)) : Higher u.o (z/u.k^2) 0 :=
  (divide u.ho (pow_ne_zero 2 u.kn) h).mono (by rw [u.ho.pow u.kn,u.ok]; norm_num)

theorem dropY (h : u.Ordinary a) (hn : u.Y ≠ 0) (he : u.o u.Y = -b)
    (hh : Higher u.o (6*u.Y*u.P^2*z) (-(2+2*a+b))) :
    Higher u.o (z/u.k^2) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ht : Higher u.o (z*u.P^2*u.Y) (-(2+2*a+b)) := by
    apply kill (ofNat_mem u.F 6) (by norm_num)
    convert hh using 1; ring
  exact normalize_k (dropSpeed h ((shift u.ho hn ht).mono (by rw [he]; linarith)))

theorem Growing.initialQ (h : u.Growing a) (ha : a ≤ 1) :
    Higher u.o ((a:Ser)*c u.d₀ - 4*(a:Ser) - 4 - 4*((a:Ser)+4)*u.G a) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rcases ha.eq_or_lt with rfl|hl
  · have hh := (Edge.linear h).1
    have ht : Higher u.o (u.k^2*(c u.d₀-8)-20*(4*u.P^2+u.Y^2)) (-2) := by
      apply dropSpeed h.speed
      convert hh using 1 <;> ring
    convert normalize_k ht using 1
    simp only [G,T,square,ite_true,Rat.cast_one]
    field_simp [u.kn]
    ring
  have hh := (Edge.sublinear h hl).1
  have ht : Higher u.o ((a:Ser)*u.k^2*(c u.d₀-4)-4*u.k^2-4*((a:Ser)+4)*u.Y^2) (-2) := by
    apply dropSpeed h.speed
    apply cancelRat h.speed.positive.ne'
    convert hh using 1
    ring
  convert normalize_k ht using 1
  simp only [G,T,ite_eq_right hl.ne,zero_add]
  field_simp [u.kn]

theorem Growing.initialC (h : u.Growing a) (ha : a ≤ 1) (hy : ¬ Higher u.o u.Y (-1)) :
    Higher u.o (3*(c u.d₀-2)*(a:Ser)^2+2*(a:Ser)+9-
      (18*(a:Ser)^2+58*(a:Ser))*u.G a) 0 := by
  have hs := h.speed.spin
  rw [max_eq_left ha] at hs
  obtain ⟨hn,he⟩ := exactSpin hs hy
  rcases ha.eq_or_lt with rfl|hl
  · have hh := (Edge.linear h).2
    rw [show (-5:ℚ) = -(2+2*1+1) by norm_num] at hh
    convert dropY h.speed hn he hh using 1
    simp only [G,T,square,ite_true,Rat.cast_one]
    field_simp [u.kn]
    ring
  have hh := (Edge.sublinear h hl).2
  rw [show (3+2*a:ℚ) = 2+2*a+1 by ring] at hh
  convert dropY h.speed hn he hh using 1
  simp only [G,T,ite_eq_right hl.ne,zero_add]
  field_simp [u.kn]
  ring

theorem Growing.g_large (h : u.Growing a) (ha : a ≤ 1) (hy : ¬ Higher u.o u.Y (-1)) :
    Higher u.o (u.G a-(largeG a:Ser)) 0 := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hp := h.speed.positive
  have hn : 6*a^2+10*a ≠ 0 := by nlinarith
  have ht : 6*(a:Ser)^2+10*(a:Ser) ≠ 0 := by exact_mod_cast hn
  have hh := (h.initialQ ha).mul_ge u.ho (u.bounded (u.rational (3*a)))
  apply cancelRat hn
  convert (hh.mono (show (0:ℚ) ≤ 0+0 by norm_num)).sub u.ho (h.initialC ha hy) using 1
  unfold largeG
  push_cast
  rw [mul_sub,← mul_div_assoc,mul_div_cancel_left₀ _ ht]
  ring

theorem Growing.d_eq (h : u.Growing a) (ha : a ≤ 1)
    {g : ℂ} (hg : Higher u.o (u.G a - c g) 0) : u.d₀ = dValue a g := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hn : (a:Ser) ≠ 0 := by exact_mod_cast h.speed.positive.ne'
  have hh := hg.mul_ge u.ho (u.bounded (u.rational (4*(a+4))))
  have ht : Higher u.o (c (u.d₀ - dValue a g)) 0 := by
    apply cancelRat h.speed.positive.ne'
    convert (h.initialQ ha).add u.ho (hh.mono (by norm_num)) using 1
    unfold dValue
    simp only [map_sub,map_add,map_mul,map_ofNat,map_div₀,map_ratCast]
    push_cast
    field_simp
    ring
  exact sub_eq_zero.mp (c.injective ((u.trivial (C_mem _ _) ht).trans (map_zero c).symm))

end
end QS.ClockExclusion.Site
