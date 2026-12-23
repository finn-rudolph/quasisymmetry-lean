module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform estimates on a period. Expressing these as ideals lets us
combine the algebraic balance law with pointwise estimates without
tracking constants through each identity. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Set Topology

structure Window (A : Type*) [CommRing A] where
  L : ℝ
  ev : ℝ → ℝ → A →+* ℝ
  bounded : ∀ a, ∃ C ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 L, |ev t l a| ≤ C

namespace Window

variable {A : Type*} [CommRing A] (p : Window A)

/-- Absolute value is controlled by a multiple of g. -/
def quad (g : A) : Ideal A where
  carrier := {a | ∃ C ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L, |p.ev t l a| ≤ C * p.ev t l g}
  add_mem' := by
    rintro a b ⟨C,hC,h⟩ ⟨B,hB,k⟩
    refine ⟨C+B, by positivity, ?_⟩
    filter_upwards [h,k] with t ht kt l hl
    rw [map_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (ht l hl) (kt l hl))
  zero_mem' := ⟨0, le_rfl, by simp⟩
  smul_mem' := by
    rintro a b ⟨C,hC,h⟩
    obtain ⟨B,hB,k⟩ := p.bounded a
    refine ⟨B*C, by positivity, ?_⟩
    filter_upwards [h,k] with t ht kt l hl
    rw [smul_eq_mul, map_mul, abs_mul, mul_assoc B]
    exact mul_le_mul (kt l hl) (ht l hl) (abs_nonneg _) hB

/-- Square is controlled by a multiple of g. -/
def small (g : A) : Ideal A where
  carrier := {a | ∃ C ≥ 0, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L, p.ev t l a ^ 2 ≤ C * p.ev t l g}
  add_mem' := by
    rintro a b ⟨C,hC,h⟩ ⟨B,hB,k⟩
    refine ⟨2*(C+B), by positivity, ?_⟩
    filter_upwards [h,k] with t ht kt l hl
    rw [map_add]
    linarith only [ht l hl, kt l hl, sq_nonneg (p.ev t l a - p.ev t l b)]
  zero_mem' := ⟨0, le_rfl, by simp⟩
  smul_mem' := by
    rintro a b ⟨C,hC,h⟩
    obtain ⟨B,hB,k⟩ := p.bounded a
    refine ⟨B^2*C, by positivity, ?_⟩
    filter_upwards [h,k] with t ht kt l hl
    rw [smul_eq_mul, map_mul, mul_pow, mul_assoc (B^2)]
    exact mul_le_mul (sq_le_sq.mpr ((kt l hl).trans (le_abs_self B))) (ht l hl)
      (sq_nonneg _) (sq_nonneg _)

theorem pairs (g : A) : p.small g * p.small g ≤ p.quad g := by
  apply Ideal.mul_le.mpr
  rintro a ⟨C,hC,h⟩ b ⟨B,hB,k⟩
  refine ⟨C+B, by positivity, ?_⟩
  filter_upwards [h,k] with t ht kt l hl
  rw [map_mul, abs_mul]
  have ha := ht l hl
  have hb := kt l hl
  rw [← sq_abs] at ha hb
  nlinarith only [ha, hb, sq_nonneg (|p.ev t l a| - |p.ev t l b|),
    sq_nonneg |p.ev t l a|, sq_nonneg |p.ev t l b|]

theorem small_of_le {g a : A} (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L,
    p.ev t l a ^ 2 ≤ p.ev t l g) : a ∈ p.small g :=
  ⟨1, zero_le_one, by simpa using h⟩

theorem small_mono {g h : A} (hle : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L,
    p.ev t l g ≤ p.ev t l h) : p.small g ≤ p.small h := by
  rintro a ⟨C,hC,h⟩
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hle] with t ht kt l hl
  exact (ht l hl).trans (mul_le_mul_of_nonneg_left (kt l hl) hC)

theorem small_of_mul {a b g : A} (h : b*g ∈ p.quad g)
    (hle : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L, p.ev t l a ^ 2 ≤ p.ev t l (b*g)) :
    a ∈ p.small g := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [h,hle] with t ht kt l hl
  exact (kt l hl).trans ((le_abs_self _).trans (ht l hl))

theorem self_mem_quad {g : A} (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ l ∈ Icc 0 p.L, 0 ≤ p.ev t l g) :
    g ∈ p.quad g := by
  refine ⟨1, zero_le_one, ?_⟩
  filter_upwards [h] with t ht l hl
  rw [one_mul, abs_of_nonneg (ht l hl)]

end Window

end QS.SliceDrift
