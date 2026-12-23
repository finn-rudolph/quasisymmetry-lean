module

public import QS.Defs.PressureRows
import QS.Lib.PressureInputTable
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Ring

/-! **`C₄₃` from the triple before the last pivot.** With `F = beforeFree d 4 (shape d 3)` and
`shape d 4 = advance d 4 (shape d 3)`, which adds `free · u⁴` to the binormal of `F` only:

`5 · C d 4 3 = [u v³] Pv d F - 4 · [v⁴] Pu d F` (`five_C43`).

The proof is a congruence modulo `u^k`: `UEq k f g` says that `f` and `g` have the same
coefficients of `u^i v^j` for all `i < k`. It is preserved by sums, products, `Pressure.D`
(coefficientwise, no smoothness needed), `∂v`, scalars, and lowered by one by `∂u` and `R`.
Adding `free · u⁴` to `L` keeps the triple congruent modulo `u⁴`, so `W` is congruent modulo
`u³` (one `R`), `Xu` modulo `u³`, `Xv` modulo `u⁴`, and `Pu`, `Pv` modulo `u³`. The two
coefficients of the terminal row `[u⁰ v³]` have `u`-degree `0` and `1`. No hypothesis on `d`
is needed. -/

@[expose] public section

namespace QS.PressureQuartic

open QS MvPolynomial
open QS.PressureInput (key degree_key coeff_D_any)

noncomputable section

/-- `f ≡ g` modulo `u^k`: equal coefficients of every `u^i v^j` with `i < k`. -/
def UEq (k : ℕ) (f g : Pressure.Poly) : Prop := ∀ e : Fin 2 →₀ ℕ, e 0 < k → f.coeff e = g.coeff e

section UEq

variable {k : ℕ} {f g f' g' : Pressure.Poly}

theorem UEq.refl (k : ℕ) (f : Pressure.Poly) : UEq k f f := fun _ _ => rfl

theorem UEq.mono {k' : ℕ} (h : UEq k f g) (hk : k' ≤ k) : UEq k' f g := fun e he => h e (by omega)

theorem UEq.add (h₁ : UEq k f g) (h₂ : UEq k f' g') : UEq k (f + f') (g + g') := fun e he => by
  rw [QS.PressureInput.coeff_add', QS.PressureInput.coeff_add', h₁ e he, h₂ e he]

theorem UEq.neg (h : UEq k f g) : UEq k (-f) (-g) := fun e he => by rw [coeff_neg, coeff_neg, h e he]

theorem UEq.sub (h₁ : UEq k f g) (h₂ : UEq k f' g') : UEq k (f - f') (g - g') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h₁.add h₂.neg

theorem UEq.mul (h₁ : UEq k f g) (h₂ : UEq k f' g') : UEq k (f * f') (g * g') := fun e he => by
  classical
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [Finset.mem_antidiagonal] at hc
  have h0 : c.1 0 + c.2 0 = e 0 := by rw [← hc]; rfl
  rw [h₁ c.1 (by omega), h₂ c.2 (by omega)]

theorem UEq.mul_left (h : UEq k f g) (a : Pressure.Poly) : UEq k (a * f) (a * g) := (UEq.refl k a).mul h

theorem UEq.D (h : UEq k f g) : UEq k (Pressure.D f) (Pressure.D g) := fun e he => by
  rw [coeff_D_any, coeff_D_any, h e he]

theorem UEq.du (h : UEq (k + 1) f g) : UEq k (Pressure.du f) (Pressure.du g) := fun e he => by
  have h0 : (e + Finsupp.single (0 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = e 0 + 1 := by simp
  rw [Pressure.du, Pressure.du, coeff_pderiv, coeff_pderiv, h _ (by omega)]

theorem UEq.dv (h : UEq k f g) : UEq k (Pressure.dv f) (Pressure.dv g) := fun e he => by
  have h0 : (e + Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = e 0 := by simp
  rw [Pressure.dv, Pressure.dv, coeff_pderiv, coeff_pderiv, h _ (by omega)]

theorem UEq.R (h : UEq (k + 1) f g) : UEq k (Pressure.R f) (Pressure.R g) :=
  ((h.mono (Nat.le_succ k)).dv.mul_left _).sub (h.du.mul_left _)

/-- Adding a multiple of `u^k` keeps the congruence modulo `u^k`. -/
theorem ueq_add_u_pow (f a : Pressure.Poly) (k : ℕ) : UEq k (f + a * Pressure.u ^ k) f := fun e he => by
  classical
  have hz : (a * Pressure.u ^ k).coeff e = 0 := by
    rw [mul_comm, Pressure.u, coeff_mul]
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_antidiagonal] at hc
    have h0 : c.1 0 + c.2 0 = e 0 := by rw [← hc]; rfl
    have hne : Finsupp.single (0 : Fin 2) k ≠ c.1 := fun hs => by
      have : (Finsupp.single (0 : Fin 2) k) 0 = c.1 0 := by rw [hs]
      simp at this
      omega
    rw [coeff_X_pow, ite_eq_right_iff.mpr (fun h => absurd h hne), zero_mul]
  rw [QS.PressureInput.coeff_add', hz, add_zero]

end UEq

/-! ### The shape operations -/

/-- Componentwise congruence of triples. -/
def UEqT (k : ℕ) (X Y : Pressure.Triple) : Prop := UEq k X.N Y.N ∧ UEq k X.L Y.L ∧ UEq k X.T Y.T

variable {d : PressureData} {k : ℕ} {X Y : Pressure.Triple}

theorem UEqT.mono {k' : ℕ} (h : UEqT k X Y) (hk : k' ≤ k) : UEqT k' X Y :=
  ⟨h.1.mono hk, h.2.1.mono hk, h.2.2.mono hk⟩

theorem ueqT_Xl (h : UEqT k X Y) : UEqT k (Pressure.Xl d X) (Pressure.Xl d Y) :=
  ⟨(h.1.D.add (h.2.2.mul_left _)).sub (h.2.1.mul_left _), h.2.1.D.add (h.1.mul_left _),
    ((UEq.refl k 1).add h.2.2.D).sub (h.1.mul_left _)⟩

theorem ueqT_W (h : UEqT (k + 1) X Y) : UEqT k (Pressure.W d X) (Pressure.W d Y) :=
  ⟨(ueqT_Xl (h.mono (Nat.le_succ k))).1.add (h.1.R.mul_left _),
    (ueqT_Xl (h.mono (Nat.le_succ k))).2.1.add (h.2.1.R.mul_left _),
    (ueqT_Xl (h.mono (Nat.le_succ k))).2.2.add (h.2.2.R.mul_left _)⟩

theorem ueq_dot {a b a' b' : Pressure.Triple} (ha : UEqT k a a') (hb : UEqT k b b') :
    UEq k (Pressure.dot a b) (Pressure.dot a' b') :=
  ((ha.1.mul hb.1).add (ha.2.1.mul hb.2.1)).add (ha.2.2.mul hb.2.2)

theorem ueq_Pu (h : UEqT (k + 1) X Y) : UEq k (Pressure.Pu d X) (Pressure.Pu d Y) :=
  (ueq_dot (ueqT_W h) ⟨h.1.du, h.2.1.du, h.2.2.du⟩).sub (UEq.refl k _)

theorem ueq_Pv (h : UEqT (k + 1) X Y) : UEq k (Pressure.Pv d X) (Pressure.Pv d Y) :=
  (ueq_dot (ueqT_W h) ⟨(h.1.mono (Nat.le_succ k)).dv, (h.2.1.mono (Nat.le_succ k)).dv,
    (h.2.2.mono (Nat.le_succ k)).dv⟩).sub (UEq.refl k _)

/-- `advance` adds `free · u^m` to the binormal only. -/
theorem ueqT_advance (d : PressureData) (m : ℕ) (X : Pressure.Triple) :
    UEqT m (Pressure.advance d m X) (Pressure.beforeFree d m X) :=
  ⟨UEq.refl _ _, ueq_add_u_pow _ _ m, UEq.refl _ _⟩

/-! ### The coefficient `C₄₃` -/

theorem coeff_terminal_zero (d : PressureData) (X : Pressure.Triple) (m j : ℕ) (l : ℝ) :
    Pressure.coeff (Pressure.terminal d X m) 0 j l =
      (1 / ((m : ℝ) + 1)) * (if j = m - 1 then
        Pressure.coeff (Pressure.Pv d X) 1 j l - ((j : ℝ) + 1) * Pressure.coeff (Pressure.Pu d X) 0 (j + 1) l
        else 0) := by
  have e1 : Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j + Finsupp.single 0 1 = key 1 j := by
    ext c; fin_cases c <;> simp [key]
  have e2 : Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j + Finsupp.single 1 1 = key 0 (j + 1) := by
    ext c; fin_cases c <;> simp [key]
  have hdeg : (Finsupp.single (0 : Fin 2) 0 + Finsupp.single 1 j).degree = j := by
    simp
  simp only [Pressure.coeff, Pressure.terminal, Pressure.scalar, Pressure.axial, coeff_C_mul,
    Pressure.degreePart, coeff_homogeneousComponent, hdeg]
  split_ifs with hj
  · simp only [Pressure.du, Pressure.dv, coeff_sub, coeff_pderiv, e1, e2, Pi.mul_apply, Pi.sub_apply,
      Pi.add_apply, Pi.natCast_apply, Pi.one_apply]
    have k1 : key 1 j = Finsupp.single 0 1 + Finsupp.single 1 j := rfl
    have k2 : key 0 (j + 1) = Finsupp.single 0 0 + Finsupp.single 1 (j + 1) := rfl
    rw [k1, k2]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    norm_num
    exact Or.inl (mul_comm _ _)
  · simp

/-- `5 C₄₃` is read off `Pu`, `Pv` of `beforeFree d 4 (shape d 3)`. -/
theorem five_C43 (d : PressureData) (l : ℝ) :
    5 * Pressure.C d 4 3 l =
      Pressure.coeff (Pressure.Pv d (Pressure.beforeFree d 4 (Pressure.shape d 3))) 1 3 l -
        4 * Pressure.coeff (Pressure.Pu d (Pressure.beforeFree d 4 (Pressure.shape d 3))) 0 4 l := by
  have hX := ueqT_advance d 4 (Pressure.shape d 3)
  have hu := ueq_Pu (d := d) (hX.mono (show 3 + 1 ≤ 4 by norm_num))
  have hv := ueq_Pv (d := d) (hX.mono (show 3 + 1 ≤ 4 by norm_num))
  have hs : Pressure.shape d 4 = Pressure.advance d 4 (Pressure.shape d 3) := rfl
  unfold Pressure.C Pressure.column
  rw [hs, show 4 - 1 - 3 = 0 by norm_num, coeff_terminal_zero, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  simp only [Pressure.coeff]
  rw [hu _ (by simp), hv _ (by simp)]
  push_cast
  ring

end

end QS.PressureQuartic
