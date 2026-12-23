module

public import QS.Proofs.TransverseGradingRows
import Mathlib.Tactic.Ring

/-! Reading the two filtered identities in an arbitrary complex chart.
Keep the equalities in the ambient field so that clearing the pivots
does not require a separate calculation in quotient rings. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open Projective

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {B : Subalgebra ℂ F} {m : Ideal B}

/-- Vanishing to order at least n in an ideal of the chart. -/
def Van {B : Subalgebra ℂ F} (m : Ideal B) (n : ℕ) (x : F) :=
  ∃ a : B, a ∈ m^n ∧ a.val = x

namespace Van

variable {i j : ℕ} {x y : F}

theorem mem (h : Van m i x) : x ∈ B := by
  obtain ⟨a,_,rfl⟩ := h
  exact a.property

theorem ideal {a : B} (h : Van m i a.val) : a ∈ m^i := by
  obtain ⟨b,hb,e⟩ := h
  exact (Subtype.ext e : b = a) ▸ hb

theorem base (h : x ∈ B) : Van m 0 x := ⟨⟨_,h⟩,by simp,rfl⟩

theorem one : Van m 0 1 := base (one_mem _)

theorem here {a : B} (h : a ∈ m) : Van m 1 a.val := ⟨a,by rwa [pow_one],rfl⟩

theorem scalar (c : ℂ) : Van m 0 (algebraMap ℂ F c) := base (B.algebraMap_mem _)

theorem num (i : ℕ) [i.AtLeastTwo] : Van m 0 (OfNat.ofNat i) :=
  base (ofNat_mem _ _)

theorem mono (h : Van m i x) (le : j ≤ i) : Van m j x := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨_,Ideal.pow_le_pow_right le h,rfl⟩

theorem add (h : Van m i x) (g : Van m i y) : Van m i (x+y) := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := g
  exact ⟨a+b,add_mem h g,rfl⟩

theorem sub (h : Van m i x) (g : Van m i y) : Van m i (x-y) := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := g
  exact ⟨a-b,sub_mem h g,rfl⟩

theorem neg (h : Van m i x) : Van m i (-x) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨-a,neg_mem h,rfl⟩

theorem mul (h : Van m i x) (g : Van m j y) : Van m (i+j) (x*y) := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,g,rfl⟩ := g
  exact ⟨a*b,by rw [pow_add]; exact Ideal.mul_mem_mul h g,rfl⟩

theorem scale (h : Van m i x) (g : y ∈ B) : Van m i (y*x) := by
  simpa only [zero_add] using (base g).mul h

theorem times (h : Van m i x) (g : y ∈ B) : Van m i (x*y) := h.mul (base g)

theorem pow (h : Van m i x) (n : ℕ) : Van m (i*n) (x^n) := by
  obtain ⟨a,h,rfl⟩ := h
  exact ⟨a^n,by rw [pow_mul]; exact Ideal.pow_mem_pow h n,rfl⟩

theorem frac (h : Van m i x) (k : ℕ) [k.AtLeastTwo] : Van m i (x/OfNat.ofNat k) := by
  rw [div_eq_mul_inv]
  exact h.times (by simpa only [map_inv₀,map_ofNat] using
    B.algebraMap_mem (OfNat.ofNat k : ℂ)⁻¹)

theorem congr (h : Van m i x) (e : x = y) : Van m i y := e ▸ h

end Van

variable [Algebra ℝ F] {z : Jet F}

structure Slots (z : Jet F) {B : Subalgebra ℂ F} (m : Ideal B) : Prop where
  scalar : ∀ a : ℝ, algebraMap ℝ F a ∈ B
  pn : z.p ≠ 0
  vx : Van m 1 (z.X/z.p)
  vt : Van m 1 (z.T/z.p)
  va : Van m 1 (a₀ z/z.p)
  vb : Van m 1 (angular z/z.p)
  vs : Van m 1 (second z/z.p^2)
  vc : Van m 1 z.p⁻¹
  vk : Van m 1 (k₀ z/z.p^2)
  vr : Van m 2 z.r
  pivot : z.p^2/z.G ∈ B

namespace Slots

variable (q : Slots z m)
include q

theorem factor {extra : Prop} {n j : ℕ} {x : F} (h : Factor z extra n j x)
    (e : extra → Van m 1 (e₀ z/z.p^2)) : Van m j (x/z.p^n) := by
  induction h with
  | x => rw [pow_one]; exact q.vx
  | p => rw [pow_one,div_self q.pn]; exact .one
  | t => rw [pow_one]; exact q.vt
  | a => rw [pow_one]; exact q.va
  | b => rw [pow_one]; exact q.vb
  | s => exact q.vs
  | k => exact q.vk
  | e t => exact e t
  | r => rw [pow_zero,div_one]; exact q.vr
  | real c => rw [pow_zero,div_one]; exact .base (q.scalar _)
  | mul h g ih jh =>
    rw [pow_add,← div_mul_div_comm]
    exact ih.mul jh
  | @pow i j x h d ih =>
    cases d with
    | zero => simp only [mul_zero,pow_zero,div_one]; exact .one
    | succ d =>
      rw [pow_mul,← div_pow]
      exact ih.pow _
  | frac h k ih => rw [div_right_comm]; exact ih.frac _
  | minus h ih => rw [neg_div]; exact ih.neg

end Slots

end
end QS.RankTransverse.V.Fast.Grading
