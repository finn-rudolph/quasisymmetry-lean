module

public import QS.Proofs.CoreBinormalSymbols
public import QS.Proofs.CoreBinormalFrame
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Transverse resolution of a principal symbol. The tangent need not be normalized. -/

public section
namespace QS.CoreBinormal
open scoped ContDiff Topology
open Filter Set QS.CoreVariation

/-- On the axis the magnetic field is a nonzero multiple of n × e. -/
structure Plane (n e b : E3) : Prop where
  nn : inner ℝ n n = 1
  ee : inner ℝ e e = 1
  ne : inner ℝ n e = 0
  tangent : ∃ c : ℝ, c ≠ 0 ∧ b = c • cross n e

variable {n e b x o : E3} {r c : ℝ} {Γ W : Set E3} {B K : E3 → E3} {p Ψ : E3 → ℝ}

@[expose] noncomputable def inward (o : E3) (r : ℝ) (x : E3) := r⁻¹ • (o - x)

theorem IsKernelFrame.plane (fr : IsKernelFrame B K p Ψ o e r c x)
    (hc : 0 < c) (hΓ : IsAxisCircle Γ o e r) (hx : x ∈ Γ) :
    Plane (inward o r x) e (B x) := by
  obtain ⟨he, hr, hΓe⟩ := hΓ
  rw [hΓe] at hx
  have hx' : inner ℝ (x - o) e = 0 ∧ ‖x - o‖ = r := hx
  constructor
  · rw [real_inner_self_eq_norm_sq, inward, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), norm_sub_rev, hx'.2, inv_mul_cancel₀ hr.ne', one_pow]
  · rw [real_inner_self_eq_norm_sq, he, one_pow]
  · rw [inward, real_inner_smul_left, ← neg_sub, inner_neg_left, hx'.1, neg_zero, mul_zero]
  · refine ⟨c * r, (mul_pos hc hr).ne', ?_⟩
    rw [inward, cross_smul_left, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one,
      fr.field_eq, rotationField, cross_swap (o - x) e, ← neg_sub x o,
      show cross e (-(x - o)) = -cross e (x - o) by
        rw [← neg_one_smul ℝ (x - o), cross_smul_right, neg_one_smul], neg_neg]

theorem IsKernelFrame.normal (fr : IsKernelFrame B K p Ψ o e r c x) (hr : 0 < r) :
    inner ℝ (inward o r x) (fderiv ℝ B x (inward o r x)) = 0 ∧
    inner ℝ e (fderiv ℝ B x (inward o r x)) ≠ 0 ∧
    gradient (totalPressure B p) x = (c^2 * r) • inward o r x := by
  simp only [inward, map_smul, real_inner_smul_left, real_inner_smul_right, fr.strain_normal,
    mul_zero, fr.gradient_total, smul_smul, mul_assoc, mul_inv_cancel₀ hr.ne', mul_one,
    ne_eq, mul_eq_zero, inv_eq_zero, hr.ne', fr.shear_ne, or_self, not_false_eq_true, and_self]

namespace Plane

theorem en (h : Plane n e b) : inner ℝ e n = 0 := by rw [real_inner_comm, h.ne]

theorem nb (h : Plane n e b) : inner ℝ n b = 0 := by
  obtain ⟨c, _, rfl⟩ := h.tangent
  rw [real_inner_comm, real_inner_smul_left, inner_cross_self_left, mul_zero]

theorem eb (h : Plane n e b) : inner ℝ e b = 0 := by
  obtain ⟨c, _, rfl⟩ := h.tangent
  rw [real_inner_comm, real_inner_smul_left, inner_cross_self_right, mul_zero]

theorem resolve (h : Plane n e b) (v : E3) :
    ∃ t : ℝ, v = inner ℝ n v • n + inner ℝ e v • e + t • b := by
  let w := v - (inner ℝ n v • n + inner ℝ e v • e)
  have hn : inner ℝ w n = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, h.nn, h.en, real_inner_comm v n, mul_one, mul_zero, add_zero, sub_self]
  have he : inner ℝ w e = 0 := by
    simp only [w, inner_sub_left, inner_add_left, real_inner_smul_left, h.ee, h.ne, real_inner_comm v e, mul_one, mul_zero, zero_add, sub_self]
  have hc : ‖cross n e‖ ^ 2 = 1 := by
    rw [norm_cross_sq_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      h.nn, h.ee, h.ne]
    norm_num
  have hw := smul_of_inner_eq_zero hn he
  rw [hc, one_smul] at hw
  obtain ⟨c, hc', hb⟩ := h.tangent
  refine ⟨inner ℝ w (cross n e) / c, ?_⟩
  rw [hb, smul_smul, div_mul_cancel₀ _ hc', ← hw]
  exact (add_sub_cancel ..).symm

theorem vertical (h : Plane n e b) (v : E3) (hn : inner ℝ n v = 0)
    (hb : inner ℝ b v = 0) : v = inner ℝ e v • e := by
  have hb2 : inner ℝ b b ≠ 0 := by
    obtain ⟨c, hc, heq⟩ := h.tangent
    rw [heq, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      norm_cross_sq_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      h.nn, h.ee, h.ne]
    simp [hc]
  obtain ⟨t, ht⟩ := h.resolve v
  rw [hn, zero_smul, zero_add] at ht
  have hh := congrArg (inner ℝ b) ht
  rw [hb, inner_add_right, real_inner_smul_right, real_inner_comm e b, h.eb, mul_zero,
    zero_add, real_inner_smul_right] at hh
  rw [(mul_eq_zero.mp hh.symm).resolve_right hb2, zero_smul, add_zero] at ht
  exact ht

end Plane

theorem inner_unitVec (v : E3) (i : Fin 3) : inner ℝ v (unitVec i) = v i := by
  simp [unitVec, EuclideanSpace.inner_single_right]

theorem inner_sum (v w : E3) : inner ℝ v w = ∑ i, v i * w i := by
  rw [inner_eq_sum3, Fin.sum_univ_three]

theorem mat_sum (M : E3 →L[ℝ] E3) (v : E3) (i : Fin 3) :
    M v i = ∑ j, v j * M (unitVec j) i := by
  rw [E3.endo_apply_eq, Fin.sum_univ_three]
  rfl

namespace Scan.Jet
variable {P : Scan x} {d : ℕ} {f : E3 → ℝ}

theorem resolve (h : P.Jet W d f) (hp : Plane n e b) {l : List E3} (hl : l.length + 1 = d)
    (hb : P.sym f (b :: l) = 0) (v : E3) :
    P.sym f (v :: l) =
      inner ℝ n v * P.sym f (n :: l) + inner ℝ e v * P.sym f (e :: l) := by
  obtain ⟨t, ht⟩ := hp.resolve v
  let F := fun i => P.sym f (unitVec i :: l)
  have hv (w : E3) : P.sym f (w :: l) = ∑ i, w i * F i := h.expand w hl
  calc
    _ = ∑ i, (inner ℝ n v • n + inner ℝ e v • e + t • b) i * F i := by
      rw [hv, ← ht]
    _ = inner ℝ n v * P.sym f (n :: l) + inner ℝ e v * P.sym f (e :: l) +
        t * P.sym f (b :: l) := by
      simp only [hv, Finset.mul_sum, ← Finset.sum_add_distrib, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, add_mul, mul_assoc]
    _ = _ := by rw [hb, mul_zero, add_zero]

theorem trace (h : P.Jet W d f) (hp : Plane n e b) {l : List E3} (hl : l.length + 2 = d)
    (hb : ∀ w, P.sym f (b :: w :: l) = 0) (M : E3 →L[ℝ] E3) :
    ∑ j, P.sym f (unitVec j :: M (unitVec j) :: l) =
      P.sym f (M n :: n :: l) + P.sym f (M e :: e :: l) := by
  have hm (v : E3) : (∑ j, v j * P.sym f (v :: M (unitVec j) :: l)) =
      P.sym f (M v :: v :: l) := by
    rw [h.expand (M v) (by simp; omega)]
    calc
      _ = ∑ j, ∑ i, v j * (M (unitVec j) i * P.sym f (unitVec i :: v :: l)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h.perm (List.Perm.swap _ _ l), h.expand (M (unitVec j)) (by simp; omega),
          Finset.mul_sum]
      _ = _ := by
        rw [Finset.sum_comm]
        simp only [mat_sum M v, Finset.sum_mul, mul_assoc]
  rw [← hm, ← hm, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by
    rw [h.resolve hp (by simp; omega) (hb _) (unitVec j), inner_unitVec, inner_unitVec]

end Scan.Jet
end QS.CoreBinormal
