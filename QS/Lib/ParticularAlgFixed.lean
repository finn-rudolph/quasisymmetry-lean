module

public import QS.Lib.ParticularAlgNear
public import QS.Lib.ParticularAlgPrescribed
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Constants, reality, and the two possible polar signs. -/

@[expose] public section

namespace QS.ParticularAlg

open TaylorField LaurentSeries

noncomputable section

def Fixed (a : Germ) := relative 1 a = 0

structure RealConst (a : Germ) : Prop where
  fixed : Fixed a
  real : laurentConj a = a

structure Sign (j : Germ) : Prop where
  fixed : Fixed j
  sq : j^2 = -1
  imag : laurentConj j = -j

variable {k x y a b j : Germ} {V : ValuationSubring Germ}

namespace Fixed

theorem scalar (c : ℂ) : Fixed (algebraMap ℂ Germ c) := (relative 1).map_algebraMap c

theorem add (ha : Fixed a) (hb : Fixed b) : Fixed (a+b) := by
  rw [Fixed, map_add, show relative 1 a = 0 from ha, show relative 1 b = 0 from hb, add_zero]

theorem sub (ha : Fixed a) (hb : Fixed b) : Fixed (a-b) := by
  rw [Fixed, map_sub, show relative 1 a = 0 from ha, show relative 1 b = 0 from hb, sub_zero]

theorem mul (ha : Fixed a) (hb : Fixed b) : Fixed (a*b) := by
  rw [Fixed, Derivation.leibniz, show relative 1 a = 0 from ha,
    show relative 1 b = 0 from hb, smul_zero, smul_zero, add_zero]

theorem sq (ha : Fixed a) : Fixed (a^2) := by rw [pow_two]; exact ha.mul ha

theorem D (ha : Fixed a) : derivative ℂ a = 0 := by simpa [Fixed, relative_apply] using ha

theorem mem (ha : Fixed a) (k : Germ) : a ∈ alg k := by
  obtain ⟨c, rfl⟩ := relative_constants one_ne_zero _ ha
  exact const_mem k c

theorem near (ha : Fixed a) (h : Pole k x V) : Near V.valuation a a :=
  h.base (ha.mem _)

end Fixed

theorem Sign.ne (hj : Sign j) : j ≠ 0 := by
  have h := hj.sq
  rintro rfl
  simp at h

theorem Sign.separate (hj : Sign j) (ha : laurentConj a = a) (hb : laurentConj b = b)
    (h : a = j*b) : a = 0 ∧ b = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have e := congrArg laurentConj h
  rw [ha, map_mul, hj.imag, hb] at e
  have h₀ : a = 0 := by linear_combination (h + e)/2
  exact ⟨h₀, (mul_eq_zero.mp (h.symm.trans h₀)).resolve_left hj.ne⟩

theorem separate_k {p : Germ} (hk : k ≠ 0) (hp : p ≠ 0)
    (hd : derivative ℂ k = k*p) (ha : Fixed a) (hb : Fixed b)
    (he : a = b*k^2) : a = 0 ∧ b = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h : relative 1 k = k*p := by rw [relative_apply, hd, div_one]
  have hz : relative 1 (b*k^2) = 0 := by rw [← he]; exact ha
  rw [Derivation.leibniz, show relative 1 b = 0 from hb, smul_zero, add_zero, smul_eq_mul,
    Origin.d_sq, h] at hz
  have hb₀ := (mul_eq_zero.mp hz).resolve_right (mul_ne_zero (mul_ne_zero two_ne_zero hk)
    (mul_ne_zero hk hp))
  exact ⟨by rw [he, hb₀, zero_mul], hb₀⟩

/-- Constant and k² coefficients of the H2 matching equation.
The reality condition forces an imaginary nonzero quantity to be real. -/
theorem Sign.no_match {n H F : Germ} (hj : Sign j) (hn : RealConst n) (hn₀ : n ≠ 0)
    (ha : RealConst a) (hb : RealConst b) (hH : RealConst H) (hf : F ≠ 0)
    (hl : a + 3*j*b = 12*n*b*F)
    (hc : j*n*F = 2*(a-3*j*b)*F^2 + 2*(a+3*j*b)*H) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have h : j*n = 2*(a-3*j*b)*F + 24*n*b*H := by
    apply mul_right_cancel₀ hf
    linear_combination hc + 2*H*hl
  by_cases hb₀ : b = 0
  · simp [hb₀] at hl
    simp [hb₀, hl, hj.ne, hn₀] at h
  have he : 2*(a^2+9*b^2) + 288*n^2*b^2*H = j*(12*n^2*b) := by
    linear_combination (-12*n*b)*h + (2*(a-3*j*b))*hl + 18*b^2*hj.sq
  have ht := hj.separate (by simp only [map_add, map_mul, map_ofNat, map_pow, ha.real, hb.real,
    hH.real, hn.real]) (by simp only [map_mul, map_ofNat, map_pow, hn.real, hb.real]) he
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn₀)) hb₀ ht.2

end

end QS.ParticularAlg
