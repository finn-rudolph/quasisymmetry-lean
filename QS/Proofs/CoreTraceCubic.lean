module

public import QS.Defs.Space
import QS.Lib.Vector3
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The cubic kernel for the strain estimate.

* `cubic_injective`: a symmetric cubic `q` with `B·∇q = 0`, `c·∇q = 0`, `Δq = 0` and
  `B × c ≠ 0` vanishes. Such a cubic depends on only one coordinate, so harmonicity forces it to
  vanish. -/

public section

namespace QS.CoreTrace

open Set Filter Topology

/-- The trilinear form of a coefficient array. -/
@[expose] noncomputable def tri (q : Fin 3 → Fin 3 → Fin 3 → ℝ) (u v w : E3) : ℝ :=
  ∑ i, u i * ∑ j, ∑ k, q i j k * v j * w k

section Tri

variable (q : Fin 3 → Fin 3 → Fin 3 → ℝ)

theorem tri_combo (a b d : ℝ) (x y z v w : E3) :
    tri q (a • x + b • y + d • z) v w = a * tri q x v w + b * tri q y v w + d * tri q z v w := by
  simp only [tri, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

theorem tri_swap12 (hs : ∀ i j k, q i j k = q j i k) (u v w : E3) :
    tri q u v w = tri q v u w := by
  simp only [tri, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hs]; ring

theorem tri_swap23 (hs : ∀ i j k, q i j k = q i k j) (u v w : E3) :
    tri q u v w = tri q u w v := by
  simp only [tri]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hs]; ring

theorem tri_basis (i j k : Fin 3) :
    tri q (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1) =
      q i j k := by
  simp [tri, PiLp.single_apply]

end Tri

/-- `|B × c|² v = ⟨v, n⟩ n + ⟨n × v, c⟩ B - ⟨n × v, B⟩ c` with `n = B × c`. -/
theorem decomp_cross (B c v : E3) :
    ‖cross B c‖ ^ 2 • v = inner ℝ v (cross B c) • cross B c +
      inner ℝ (cross (cross B c) v) c • B - inner ℝ (cross (cross B c) v) B • c := by
  apply E3.ext3 <;>
    simp only [norm_sq_eq_sum3, cross_apply_zero, cross_apply_one, cross_apply_two, inner_eq_sum3,
      PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- **Cubic injectivity.** -/
theorem cubic_injective {B c : E3} (hn : cross B c ≠ 0) (q : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hs1 : ∀ i j k, q i j k = q j i k) (hs2 : ∀ i j k, q i j k = q i k j)
    (hB : ∀ j k, ∑ i, B i * q i j k = 0) (hc : ∀ j k, ∑ i, c i * q i j k = 0)
    (htr : ∀ k, ∑ i, q i i k = 0) : q = 0 := by
  set n := cross B c with hndef
  have hB' : ∀ v w, tri q B v w = 0 := fun v w => by
    have : tri q B v w = ∑ j, ∑ k, (∑ i, B i * q i j k) * v j * w k := by
      simp only [tri, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    simp [this, hB]
  have hc' : ∀ v w, tri q c v w = 0 := fun v w => by
    have : tri q c v w = ∑ j, ∑ k, (∑ i, c i * q i j k) * v j * w k := by
      simp only [tri, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
      ring
    simp [this, hc]
  -- slot one
  have slot1 : ∀ v w z, ‖n‖ ^ 2 * tri q v w z = inner ℝ v n * tri q n w z := fun v w z => by
    have h := congrArg (fun x => tri q x w z) (decomp_cross B c v)
    have h2 : tri q (‖n‖ ^ 2 • v) w z = ‖n‖ ^ 2 * tri q v w z := by
      have := tri_combo q (‖n‖ ^ 2) 0 0 v v v w z
      simpa using this
    rw [h2, sub_eq_add_neg, ← neg_smul, tri_combo, hB', hc'] at h
    rw [h]; ring
  have key : ∀ v w z, ‖n‖ ^ 6 * tri q v w z =
      inner ℝ v n * inner ℝ w n * inner ℝ z n * tri q n n n := fun v w z => by
    have e1 := slot1 v w z
    have e2 : ‖n‖ ^ 2 * tri q n w z = inner ℝ w n * tri q n n z := by
      rw [tri_swap12 q hs1 n w z, slot1 w n z]
    have e3 : ‖n‖ ^ 2 * tri q n n z = inner ℝ z n * tri q n n n := by
      rw [tri_swap23 q hs2, tri_swap12 q hs1, tri_swap23 q hs2 z, slot1 z n n]
    calc ‖n‖ ^ 6 * tri q v w z = ‖n‖ ^ 4 * (‖n‖ ^ 2 * tri q v w z) := by ring
      _ = ‖n‖ ^ 2 * inner ℝ v n * (‖n‖ ^ 2 * tri q n w z) := by rw [e1]; ring
      _ = inner ℝ v n * inner ℝ w n * (‖n‖ ^ 2 * tri q n n z) := by rw [e2]; ring
      _ = _ := by rw [e3]; ring
  -- the trace kills the remaining coefficient
  have htrace : ∑ i, tri q (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) n = 0 := by
    have : ∀ i, tri q (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) n =
        ∑ k, q i i k * n k := fun i => by
      simp [tri, PiLp.single_apply]
    simp only [this]
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, htr]
  have hn0 : 0 < ‖n‖ := norm_pos_iff.2 hn
  have hnnn : tri q n n n = 0 := by
    have h := congrArg (fun x => ‖n‖ ^ 6 * x) htrace
    simp only [mul_zero, Finset.mul_sum, key] at h
    have hsum : ∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ) : E3) n *
        inner ℝ (EuclideanSpace.single i (1 : ℝ) : E3) n = ‖n‖ ^ 2 := by
      rw [norm_sq_eq_sum3]
      simp only [Fin.sum_univ_three, EuclideanSpace.inner_single_left, map_one, one_mul]
      ring
    have h' : (∑ i : Fin 3, inner ℝ (EuclideanSpace.single i (1 : ℝ) : E3) n *
        inner ℝ (EuclideanSpace.single i (1 : ℝ) : E3) n) * (inner ℝ n n * tri q n n n) = 0 := by
      rw [Finset.sum_mul, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum, real_inner_self_eq_norm_sq] at h'
    have hpos : ‖n‖ ^ 2 ≠ 0 := by positivity
    exact (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hpos)).resolve_left hpos
  funext i j k
  have h := key (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) (EuclideanSpace.single k 1)
  rw [hnnn, mul_zero, tri_basis] at h
  have hpos : ‖n‖ ^ 6 ≠ 0 := by positivity
  exact (mul_eq_zero.1 h).resolve_left hpos

/-- Coefficient arrays of cubics. -/
abbrev Tensor3 : Type := Fin 3 → Fin 3 → Fin 3 → ℝ

end QS.CoreTrace
