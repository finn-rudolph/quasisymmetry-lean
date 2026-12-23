module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! A finite filtration by eigenvalues of a derivation. No domain
assumption is needed. In particular this works modulo a non-prime ideal. -/

@[expose] public section

namespace QS.ActiveClock.Euler

variable {R : Type*} [CommRing R] {D : Derivation ℤ R R} {a b x y : R} {m n : ℕ}

def Eigen (D : Derivation ℤ R R) (n : ℕ) (x : R) : Prop := D x = 2 * n * x

theorem Eigen.mul (ha : Eigen D n a) (hb : Eigen D m b) : Eigen D (n+m) (a*b) := by
  unfold Eigen at *
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, ha, hb, Nat.cast_add]
  ring

theorem Eigen.sub (ha : Eigen D n a) (hb : Eigen D n b) : Eigen D n (a-b) := by
  unfold Eigen at *
  rw [map_sub, ha, hb, mul_sub]

theorem Eigen.const (h : D a = 0) : Eigen D 0 a := by simp [Eigen, h]

theorem Eigen.nat (D : Derivation ℤ R R) (n : ℕ) : Eigen D 0 n :=
  .const (by simp)

theorem Eigen.zero (D : Derivation ℤ R R) (n : ℕ) : Eigen D n 0 := by simp [Eigen]

/-- Sum of eigenvectors with indices strictly below n. -/
def Below (D : Derivation ℤ R R) : ℕ → R → Prop
  | 0, x => x = 0
  | n+1, x => ∃ a, Eigen D n a ∧ Below D n (x-a)

namespace Below

theorem zero (D : Derivation ℤ R R) (n : ℕ) : Below D n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => exact ⟨0, .zero D _, by rwa [sub_zero]⟩

theorem step (h : Below D n x) : Below D (n+1) x :=
  ⟨0, .zero D _, by rwa [sub_zero]⟩

theorem mono (h : Below D n x) (hn : n ≤ m) : Below D m x := by
  induction hn with
  | refl => exact h
  | step _ ih => exact ih.step

theorem sub (hx : Below D n x) (hy : Below D n y) : Below D n (x-y) := by
  induction n generalizing x y with
  | zero =>
    change x = 0 at hx
    change y = 0 at hy
    rw [hx, hy, sub_zero]; exact zero _ _
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := hx
    obtain ⟨b, hb, hb'⟩ := hy
    refine ⟨a-b, ha.sub hb, ?_⟩
    rw [show x-y-(a-b) = x-a-(y-b) by ring]
    exact ih ha' hb'

theorem neg (h : Below D n x) : Below D n (-x) := by
  simpa only [zero_sub] using (zero D _).sub h

theorem add (hx : Below D n x) (hy : Below D n y) : Below D n (x+y) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

theorem mul_eigen (hx : Below D n x) (hy : Eigen D m y) : Below D (n+m) (x*y) := by
  induction n generalizing x with
  | zero =>
    change x = 0 at hx
    rw [hx, zero_mul]; exact zero _ _
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := hx
    rw [Nat.succ_add]
    refine ⟨a*y, ha.mul hy, ?_⟩
    rw [← sub_mul]
    exact ih ha'

theorem mul (hx : Below D n x) (hy : Below D (m+1) y) : Below D (n+m) (x*y) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨a, ha, ha'⟩ := hy
    change y-a = 0 at ha'
    rw [sub_eq_zero.mp ha']
    exact hx.mul_eigen ha
  | succ m ih =>
    obtain ⟨a, ha, ha'⟩ := hy
    rw [show x*y = x*(y-a) + x*a by ring]
    exact (ih ha').step.add (hx.mul_eigen ha)

theorem deriv (h : Below D n x) : Below D n (D x) := by
  induction n generalizing x with
  | zero =>
    change x = 0 at h
    rw [h, map_zero]; exact zero _ _
  | succ n ih =>
    obtain ⟨a, ha, ha'⟩ := h
    refine ⟨D a, ?_, ?_⟩
    · unfold Eigen at *
      rw [ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      simp [ha, show D 2 = 0 from D.map_natCast 2]
    · rw [← map_sub]; exact ih ha'

theorem lower (h : Below D (n+1) x) : Below D n (D x - 2 * n * x) := by
  obtain ⟨a, ha, ha'⟩ := h
  have h₁ : Eigen D 0 (2 * n : R) := Eigen.const (by simp [show D 2 = 0 from D.map_natCast 2])
  have h₂ := ha'.deriv.sub (ha'.mul_eigen h₁)
  rw [map_sub, show D a = _ from ha] at h₂
  convert h₂ using 1
  ring

theorem independent (hu : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (h : Below D n x) (he : Eigen D m x) (hlt : n ≤ m) : x = 0 := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    have hl := h.lower
    rw [show D x = _ from he, show (2 : R)*m*x-2*n*x = ↑(2*(m-n) : ℕ)*x by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : n ≤ m)]; push_cast; ring] at hl
    have ha := (Eigen.nat D (2*(m-n))).mul he
    rw [zero_add] at ha
    have hh := ih hl ha (by omega)
    exact (hu _ (by omega : 2*(m-n) ≠ 0)).mul_right_eq_zero.mp hh

end Below

structure Top (D : Derivation ℤ R R) (n : ℕ) (x a : R) : Prop where
  eigen : Eigen D n a
  rem : Below D n (x-a)

namespace Top

theorem exact_term (h : Eigen D n a) : Top D n a a :=
  ⟨h, by rw [sub_self]; exact Below.zero _ _⟩

theorem below (h : Top D n x a) : Below D (n+1) x := ⟨a, h.eigen, h.rem⟩

theorem add_lower (h : Top D n x a) (hy : Below D n y) : Top D n (x+y) a :=
  ⟨h.eigen, by rw [show x+y-a = x-a+y by ring]; exact h.rem.add hy⟩

theorem sub (h : Top D n x a) (h' : Top D n y b) : Top D n (x-y) (a-b) :=
  ⟨h.eigen.sub h'.eigen, by rw [show x-y-(a-b) = x-a-(y-b) by ring]; exact h.rem.sub h'.rem⟩

theorem mul (h : Top D n x a) (h' : Top D m y b) : Top D (n+m) (x*y) (a*b) := by
  refine ⟨h.eigen.mul h'.eigen, ?_⟩
  rw [show x*y-a*b = (x-a)*y + (y-b)*a by ring]
  exact (h.rem.mul h'.below).add (by rw [add_comm]; exact h'.rem.mul_eigen h.eigen)

theorem vanish (h : Top D n x a) (hu : ∀ k : ℕ, k ≠ 0 → IsUnit (k : R))
    (hx : x = 0) : a = 0 := by
  have hh := h.rem.neg
  rw [hx, zero_sub, neg_neg] at hh
  exact hh.independent hu h.eigen le_rfl

end Top

end QS.ActiveClock.Euler
