module

public import QS.Proofs.TransverseCenterChart
public import QS.Proofs.TransversePolarRadial
import Mathlib.Tactic.Ring

/-! The two weights for the chart at p = K = ∞. Strict inequality in
either weight gives a member of the ideal (1/p,1/K). -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Signed

open Projective

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

def Small (v : LField) : Prop :=
  ∃ a b : u.R, v = c z*a.val + l z*b.val

def Bound (n k : ℕ) (v : LField) : Prop := c z^n*l z^k*v ∈ u.R

theorem cm : c z ∈ u.R := u.chart.c.2
theorem lm : l z ∈ u.R := u.chart.l.2

theorem scalar (r : ℝ) : algebraMap ℝ LField r ∈ u.R := by
  rw [QS.PressurePlace.mapR]
  exact u.R.algebraMap_mem _

theorem tm : z.T/z.p ∈ u.R := by
  rw [← (u.recover (z.T/z.p)).1]
  exact mul_mem (neg_mem (show u.i ∈ u.R from u.R.algebraMap_mem _)) u.chart.t.2

theorem bm : angular z/z.p ∈ u.R := by
  rw [← (u.recover (angular z/z.p)).2]
  exact mul_mem (u.R.algebraMap_mem u.j) u.chart.b.2

theorem sm : second z/z.p^2 ∈ u.R := by
  rw [← (u.recover (second z/z.p^2)).2]
  exact mul_mem (u.R.algebraMap_mem u.j) u.chart.s.2

theorem am : Projective.radial z/z.p ∈ u.R := by
  rw [Projective.radial,div_div]
  exact u.chart.a.2

theorem rm (h : Correct z) : z.r ∈ u.R := by
  rw [show z.r = z.K⁻¹ from mul_left_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)
    (h.unit.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one h.unit)).symm)]
  exact u.lm

theorem invNat (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : LField)⁻¹ ∈ u.R := by
  simpa only [map_inv₀,map_ofNat] using u.scalar (OfNat.ofNat n : ℝ)⁻¹

variable {u} {v w : LField} {n m k j : ℕ}

namespace Small

theorem mem (h : u.Small v) : v ∈ u.R := by
  obtain ⟨a,b,rfl⟩ := h
  exact add_mem (mul_mem u.cm a.2) (mul_mem u.lm b.2)

theorem add (h : u.Small v) (g : u.Small w) : u.Small (v+w) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨r,s,rfl⟩ := g
  exact ⟨a+r,b+s,by simp only [Subalgebra.coe_add]; ring⟩

theorem sub (h : u.Small v) (g : u.Small w) : u.Small (v-w) := by
  obtain ⟨a,b,rfl⟩ := h
  obtain ⟨r,s,rfl⟩ := g
  exact ⟨a-r,b-s,by simp only [Subalgebra.coe_sub]; ring⟩

theorem mul (h : u.Small v) (g : w ∈ u.R) : u.Small (v*w) := by
  obtain ⟨a,b,rfl⟩ := h
  exact ⟨a*⟨_,g⟩,b*⟨_,g⟩,by simp only [Subalgebra.coe_mul]; ring⟩

theorem scale (h : u.Small v) (g : w ∈ u.R) : u.Small (w*v) := by
  rw [mul_comm]; exact h.mul g

theorem left (h : v ∈ u.R) : u.Small (c z*v) := ⟨⟨_,h⟩,0,by simp⟩
theorem right (h : v ∈ u.R) : u.Small (l z*v) := ⟨0,⟨_,h⟩,by simp⟩

theorem zero {K : Type} [CommRing K] [Algebra ℂ K] {φ : u.R →ₐ[ℂ] K}
    (hc : φ u.chart.c = 0) (hl : φ u.chart.l = 0) {x : u.R} (h : u.Small x.val) : φ x = 0 := by
  obtain ⟨a,b,e⟩ := h
  rw [show x = u.chart.c*a+u.chart.l*b from Subtype.ext e,map_add,map_mul,map_mul,hc,hl]
  simp

end Small

namespace Bound

theorem base (h : v ∈ u.R) : u.Bound 0 0 v := by simpa [Bound] using h

theorem mul (h : u.Bound n k v) (g : u.Bound m j w) : u.Bound (n+m) (k+j) (v*w) := by
  unfold Bound at *
  rw [pow_add,pow_add,show c z^n*c z^m*(l z^k*l z^j)*(v*w) =
    (c z^n*l z^k*v)*(c z^m*l z^j*w) by ring]
  exact mul_mem h g

theorem pow (h : u.Bound n k v) (d : ℕ) : u.Bound (n*d) (k*d) (v^d) := by
  unfold Bound at *
  simpa only [mul_pow,pow_mul] using pow_mem h d

theorem add (h : u.Bound n k v) (g : u.Bound n k w) : u.Bound n k (v+w) := by
  unfold Bound at *
  rw [mul_add]; exact add_mem h g

theorem sub (h : u.Bound n k v) (g : u.Bound n k w) : u.Bound n k (v-w) := by
  unfold Bound at *
  rw [mul_sub]; exact sub_mem h g

theorem minus (h : u.Bound n k v) : u.Bound n k (-v) := by
  unfold Bound at *
  rw [show c z^n*l z^k*(-v) = -(c z^n*l z^k*v) by ring]; exact neg_mem h

theorem frac (h : u.Bound n k v) (i : ℕ) [i.AtLeastTwo] :
    u.Bound n k (v/OfNat.ofNat i) := by
  unfold Bound at *
  rw [div_eq_mul_inv,← mul_assoc]; exact mul_mem h (u.invNat i)

theorem mono (h : u.Bound n k v) (hn : n ≤ m) (hk : k ≤ j) : u.Bound m j v := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simpa only [mul_one] using h.mul (show u.Bound s t 1 by
    unfold Bound; rw [mul_one]; exact mul_mem (pow_mem u.cm _) (pow_mem u.lm _))

theorem drop (h : u.Bound n k v) (hn : n ≤ m) (hk : k ≤ j) (hlt : n < m ∨ k < j) :
    u.Small (c z^m*l z^j*v) := by
  rcases hlt with a|a
  · obtain _|m := m
    · omega
    rw [pow_succ',mul_assoc (c z) _ (l z^j),mul_assoc (c z) _ v]
    exact Small.left (h.mono (Nat.le_of_lt_succ a) hk)
  obtain _|j := j
  · omega
  rw [pow_succ' (l z),mul_left_comm,mul_assoc (l z) _ v]
  exact Small.right (h.mono hn (Nat.le_of_lt_succ a))

theorem num (u : Signed z) (i : ℕ) [i.AtLeastTwo] :
    u.Bound 0 0 (OfNat.ofNat i) := base (ofNat_mem _ _)
theorem one (u : Signed z) : u.Bound 0 0 1 := base (one_mem _)
theorem real (u : Signed z) (r : ℝ) : u.Bound 0 0 (algebraMap ℝ LField r) := base (u.scalar _)
theorem tilt (u : Signed z) : u.Bound 1 0 z.X := by
  simpa only [Bound,pow_one,pow_zero,mul_one,c,← div_eq_inv_mul] using
    (show z.X/z.p ∈ u.R from u.chart.x.2)
theorem p (u : Signed z) : u.Bound 1 0 z.p := by simp [Bound,c,u.pn]
theorem t (u : Signed z) : u.Bound 1 0 z.T := by
  simpa only [Bound,pow_one,pow_zero,mul_one,c,← div_eq_inv_mul] using u.tm
theorem alpha (u : Signed z) : u.Bound 1 0 (Projective.radial z) := by
  simpa only [Bound,pow_one,pow_zero,mul_one,c,← div_eq_inv_mul] using u.am
theorem beta (u : Signed z) : u.Bound 1 0 (angular z) := by
  simpa only [Bound,pow_one,pow_zero,mul_one,c,← div_eq_inv_mul] using u.bm
theorem gamma (u : Signed z) : u.Bound 2 0 (second z) := by
  simpa only [Bound,pow_zero,mul_one,c,inv_pow,← div_eq_inv_mul] using u.sm
theorem K (u : Signed z) (h : Correct z) : u.Bound 0 1 z.K := by
  simp [Bound,l,left_ne_zero_of_mul_eq_one h.unit]

end Bound

end
end QS.RankTransverse.V.Fast.Angle.Signed
