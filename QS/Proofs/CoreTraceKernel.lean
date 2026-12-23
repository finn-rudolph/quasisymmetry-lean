module

public import QS.Proofs.CoreTraceCubic
import QS.Lib.Vector3
import Mathlib.Tactic.LinearCombination

/-! The second kernel calculation, with coefficients fixed at the base point. A two-index slice of
a free vector cubic has only one possible coefficient. The last row kills it. Taking linear
combinations of slices first removes W from the Z system. No frame change of the differential
operators is needed. -/

public section
namespace QS.CoreTrace

/-- A vector-valued symmetric cubic, indexed by a derivative and then the component. -/
abbrev VectorCubic := Fin 3 → Tensor3

/-- At the axis B, c, e are the three mutually perpendicular directions.
We only need the two spanning conclusions. -/
structure Axes (B c e : E3) : Prop where
  bc : cross B c ≠ 0
  e_ne : e ≠ 0
  along_e : ∀ w : Fin 3 → ℝ, (∑ i, B i * w i) = 0 → (∑ i, c i * w i) = 0 →
    ∃ a : ℝ, ∀ i, w i = e i * a
  along_c : ∀ w : Fin 3 → ℝ, (∑ i, B i * w i) = 0 → (∑ i, e i * w i) = 0 →
    ∃ a : ℝ, ∀ i, w i = c i * a

theorem inner_sum (x y : E3) : inner ℝ x y = ∑ i, x i * y i := by
  rw [inner_eq_sum3, Fin.sum_univ_three]

theorem along_cross {B c e : E3} {s : ℝ} (hne : cross B c ≠ 0) (he : cross B c = s • e)
    (w : Fin 3 → ℝ) (hb : ∑ i, B i * w i = 0) (hc : ∑ i, c i * w i = 0) :
    ∃ a : ℝ, ∀ i, w i = e i * a := by
  let v : E3 := WithLp.toLp 2 w
  have hv := smul_of_inner_eq_zero (v := v) (B := B) (K := c)
    (by rw [real_inner_comm, inner_sum]; exact hb)
    (by rw [real_inner_comm, inner_sum]; exact hc)
  have hp : ‖cross B c‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hne)
  refine ⟨inner ℝ v (cross B c) * s / ‖cross B c‖ ^ 2, fun i => ?_⟩
  have h := congrArg (fun z : E3 => z i) hv
  simp only [PiLp.smul_apply, smul_eq_mul] at h
  rw [← mul_div_assoc, eq_div_iff hp, mul_comm, show w i = v i from rfl, h]
  conv_lhs => rhs; rw [he, PiLp.smul_apply, smul_eq_mul]
  ring

theorem some_component {v : E3} (hv : v ≠ 0) : ∃ i : Fin 3, v i ≠ 0 := by
  by_contra! h
  exact hv (by ext i; exact h i)

variable {B c e : E3} {M : Fin 3 → Fin 3 → ℝ} {P : Fin 3 → ℝ}

/-- The homogeneous equations common to W and to Z when W disappears.
T has one output and two derivative indices. -/
structure FreeSlice (B c : E3) (T : Tensor3) : Prop where
  symm : ∀ m i j, T m i j = T m j i
  normalB : ∀ i j, ∑ m, B m * T m i j = 0
  normalC : ∀ i j, ∑ m, c m * T m i j = 0
  drift : ∀ m j, ∑ i, B i * T m i j = 0
  div : ∀ j, ∑ i, T i i j = 0

theorem FreeSlice.form {T : Tensor3} (h : FreeSlice B c T) (ax : Axes B c e) :
    ∃ r : ℝ, ∀ m i j, T m i j = e m * (c i * (c j * r)) := by
  obtain ⟨m, hm⟩ := some_component ax.e_ne
  have hc : c ≠ 0 := fun h0 => ax.bc (by rw [h0, cross_zero_right])
  obtain ⟨k, hk⟩ := some_component hc
  choose u hu using fun i j => ax.along_e (fun m => T m i j) (h.normalB i j) (h.normalC i j)
  have hb : ∀ j, ∑ i, B i * u i j = 0 := by
    intro j
    apply mul_left_cancel₀ hm
    rw [mul_zero, Finset.mul_sum, ← h.drift m j]
    exact Finset.sum_congr rfl fun i _ => by rw [hu]; ring
  have he : ∀ j, ∑ i, e i * u i j = 0 := by
    intro j
    simpa only [hu] using h.div j
  choose d hd using fun j => ax.along_c (fun i => u i j) (hb j) (he j)
  have hs : ∀ j, c k * d j = c j * d k := by
    intro j
    apply mul_left_cancel₀ hm
    simpa only [hu, hd] using h.symm m k j
  refine ⟨d k / c k, fun l i j => ?_⟩
  rw [hu, hd, ← mul_div_assoc, ← hs, mul_div_cancel_left₀ _ hk]

/-- The last row, evaluated on a two-index slice of Z. -/
@[expose] noncomputable def lastRow (P : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ)
    (c : E3) (T : Tensor3) : ℝ :=
  (∑ m, P m * ∑ i, T m i i) + 2 * ∑ k, c k * ∑ i, ∑ j, M i j * T j k i

theorem lastRow_sub (P : Fin 3 → ℝ) (M : Fin 3 → Fin 3 → ℝ) (c : E3)
    (a b : ℝ) (T U : Tensor3) :
    lastRow P M c (fun m i j => a * T m i j - b * U m i j) =
      a * lastRow P M c T - b * lastRow P M c U := by
  simp only [lastRow, Fin.sum_univ_three]
  ring

/-- The scalar multiple of e ⊗ c ⊗ c is detected by `lastRow`. -/
theorem FreeSlice.kill {T : Tensor3} (h : FreeSlice B c T) (ax : Axes B c e)
    (hp : ∑ m, P m * e m = 0)
    (hm : ∑ i, c i * (∑ j, M i j * e j) ≠ 0) (hz : lastRow P M c T = 0) :
    ∀ m i j, T m i j = 0 := by
  obtain ⟨r, hr⟩ := h.form ax
  have h1 : ∑ m, P m * (∑ i, T m i i) = 0 := by
    calc _ = (∑ m, P m * e m) * ∑ i, c i * (c i * r) := by
              simp only [hr, ← Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [hp, zero_mul]
  have h2 : (∑ k, c k * ∑ i, ∑ j, M i j * T j k i) =
      ‖c‖ ^ 2 * ((∑ i, c i * ∑ j, M i j * e j) * r) := by
    rw [← real_inner_self_eq_norm_sq, inner_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hr, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr
    (fun h0 => ax.bc (by rw [h0, cross_zero_right])))
  rw [lastRow, h1, h2, zero_add] at hz
  have hr0 := (mul_eq_zero.mp ((mul_eq_zero.mp
    ((mul_eq_zero.mp hz).resolve_left (by norm_num))).resolve_left hc)).resolve_left hm
  simp [hr, hr0]

/-- Traced system, with the distinguished derivative index first. F encodes
the coefficient of W in the second row, and H is ∇(DH). -/
structure Frozen (B c : E3) (M : Fin 3 → Fin 3 → ℝ) (P G F H : Fin 3 → ℝ)
    (W Z : VectorCubic) : Prop where
  free : ∀ k, FreeSlice B c (W k)
  sw : ∀ k m i j, W k m i j = W i m k j
  sz : ∀ k m i j, Z k m i j = Z i m k j
  symm : ∀ k m i j, Z k m i j = Z k m j i
  normB : ∀ k i j, (∑ m, B m * Z k m i j) + (∑ m, F m * W k m i j) = 0
  normC : ∀ k i j, (∑ m, H m * W k m i j) + (∑ m, c m * Z k m i j) = 0
  drift : ∀ k m j, ∑ i, B i * Z k m i j = 0
  div : ∀ k j, ∑ i, Z k i i j = 0
  last : ∀ k, (∑ m, G m * (∑ i, W k m i i)) + lastRow P M c (Z k) = 0

namespace Frozen
variable {G F H : Fin 3 → ℝ} {W Z : VectorCubic}
variable (h : Frozen B c M P G F H W Z) (ax : Axes B c e)
include h ax

/-- W has no binormal derivative. Its slices are proportional to c. -/
theorem w_prop (a k m i j : Fin 3) : c a * W k m i j = c k * W a m i j := by
  obtain ⟨r,hr⟩ := (h.free i).form ax
  rw [h.sw k, h.sw a, hr, hr]
  ring

private theorem slice_sub {a k : Fin 3} (v : Fin 3 → ℝ) :
    ∀ i j, c a * (∑ m, v m * W k m i j) = c k * (∑ m, v m * W a m i j) := by
  intro i j
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by
    rw [mul_left_comm, h.w_prop ax, mul_left_comm]

variable (hp : ∑ m, P m * e m = 0) (hm : ∑ i, c i * (∑ j, M i j * e j) ≠ 0)
include hp hm

/-- Eliminate W by a linear combination of two slices. The remaining
quadratic system has zero kernel by `FreeSlice.kill`. -/
theorem z_prop (a k : Fin 3) :
    ∀ m i j, c a * Z k m i j = c k * Z a m i j := by
  let T : Tensor3 := fun m i j => c a * Z k m i j - c k * Z a m i j
  have hf : FreeSlice B c T := by
    refine ⟨fun m i j => by dsimp [T]; rw [h.symm k, h.symm a], ?_, ?_, ?_, ?_⟩
    · intro i j
      simp only [T, mul_sub, mul_left_comm (B _) (c _), Finset.sum_sub_distrib,
        ← Finset.mul_sum]
      linear_combination c a * h.normB k i j - c k * h.normB a i j -
        h.slice_sub ax (a := a) (k := k) F i j
    · intro i j
      have he : ∑ m, c m * T m i j = c a * (∑ m, c m * Z k m i j) -
          c k * (∑ m, c m * Z a m i j) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun m _ => by dsimp [T]; ring
      rw [he]
      linear_combination c a * h.normC k i j - c k * h.normC a i j -
        h.slice_sub ax (a := a) (k := k) H i j
    · intro m j
      simp only [T, mul_sub, mul_left_comm (B _) (c _), Finset.sum_sub_distrib,
        ← Finset.mul_sum, h.drift, mul_zero, sub_zero]
    · intro j
      simp only [T, Finset.sum_sub_distrib, ← Finset.mul_sum, h.div, mul_zero, sub_zero]
  have hz : lastRow P M c T = 0 := by
    have he : c a * (∑ m, G m * ∑ i, W k m i i) = c k * (∑ m, G m * ∑ i, W a m i i) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => by
        rw [mul_left_comm, h.w_prop ax, mul_left_comm]
    rw [show T = _ from rfl, lastRow_sub]
    linear_combination c a * h.last k - c k * h.last a - he
  exact fun m i j => sub_eq_zero.mp (hf.kill ax hp hm hz m i j)

/-- Injectivity of the traced system. Since the Z slices are proportional to c,
divergence gives c · Z = 0. H · e ≠ 0 then kills W, and the same quadratic
test kills each Z slice separately. -/
theorem kernel (hh : ∑ m, H m * e m ≠ 0) : W = 0 ∧ Z = 0 := by
  have hc : ∀ k i j, ∑ m, c m * Z k m i j = 0 := by
    intro k i j
    calc _ = c k * ∑ m, Z i m m j := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by rw [h.z_prop ax hp hm, h.sz m]
      _ = 0 := by rw [h.div, mul_zero]
  have hw : ∀ k m i j, W k m i j = 0 := by
    intro k m i j
    obtain ⟨r,hr⟩ := ax.along_e (fun m => W k m i j)
      ((h.free k).normalB i j) ((h.free k).normalC i j)
    have hz := h.normC k i j
    rw [hc, add_zero] at hz
    simp only [hr, ← mul_assoc, ← Finset.sum_mul] at hz
    rw [hr, (mul_eq_zero.mp hz).resolve_left hh, mul_zero]
  refine ⟨by funext k m i j; exact hw k m i j, ?_⟩
  funext k m i j
  have hf : FreeSlice B c (Z k) :=
    ⟨h.symm k, fun i j => by simpa [hw] using h.normB k i j, hc k, h.drift k, h.div k⟩
  exact hf.kill ax hp hm (by simpa [hw] using h.last k) m i j

end Frozen
end QS.CoreTrace
