module

public import QS.Proofs.FlatFrontierUniformInverse
public import QS.Proofs.FlatFrontierPeriodicBounds
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Quantitative inversion and a small preimage of the slow column.
We invert the normalized matrix for both estimates. Only the former
needs a loss when the last four rows are scaled back. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierStrip FlatFixed

def Scaled (s : ℝ) (L : Mat) (M : Plane → Mat) : Prop :=
  ∃ p : Plane, ‖p‖ = 1 ∧ ∃ a : ℝ, |s| ≤ a ∧ ∀ v i,
    L v i = if i.val < 2 then M p v i else a * M p v i

structure Block (d : FlatCollar) (η : ℝ) (s : Plane → ℝ)
    (L : Plane → Mat) (H : Plane → Vec) (M : Plane → Plane → Mat) : Prop where
  turns : SmoothPeriod η d.L s
  axis : ∀ t, s (0,t) = onAxis d t * radialT d t
  continuous : ∀ m p v, ContinuousAt (fun z : ℝ × ℝ × Plane × Vec =>
    M (z.1,z.2.1) z.2.2.1 z.2.2.2) (0,m,p,v)
  period : ∀ x ∈ Icc 0 η, Function.Periodic (fun m => M (x,m)) d.L
  join : ∀ m p, Central d m p (M (0,m) p)
  scaled : ∀ y : Plane, y.1 ∈ Icc 0 η → Scaled (s y) (L y) (M y)
  slow : SmoothPeriod η d.L H
  slow0 : ∀ t, H (0,t) = 0
  last : ∀ y : Plane, y.1 ∈ Icc 0 η → ∀ i : Fin 6, 2 ≤ i.val → H y i = 0

theorem scaled_lower {s D : ℝ} {M : Plane → Mat} {L : Mat} (h : Scaled s L M)
    (hD : 1 ≤ D) (hs : |s| ≤ D) {K : ℝ} (hK : 1 ≤ K)
    (hl : ∀ p : Plane, ‖p‖ = 1 → ∀ v, ‖v‖ ≤ K * ‖M p v‖) (v : Vec) :
    |s| * ‖v‖ ≤ K * D * ‖L v‖ := by
  obtain ⟨p,hp,a,ha,he⟩ := h
  have hd := zero_le_one.trans hD
  have hu : ‖(s : ℂ) • M p v‖ ≤ D * ‖L v‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have hb := norm_le_pi_norm (L v) i
    rw [he] at hb
    split at hb
    · exact mul_le_mul hs hb (norm_nonneg _) hd
    · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ((abs_nonneg _).trans ha)] at hb
      exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
        (hb.trans (le_mul_of_one_le_left (norm_nonneg _) hD))
  rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at hu
  refine (mul_le_mul_of_nonneg_left (hl p hp v) (abs_nonneg _)).trans ?_
  rw [mul_left_comm,mul_assoc K D]
  exact mul_le_mul_of_nonneg_left hu (zero_le_one.trans hK)

theorem scaled_preimage {s : ℝ} {M : Plane → Mat} {L : Mat} (h : Scaled s L M)
    {H : Vec} (hh : ∀ i : Fin 6, 2 ≤ i.val → H i = 0) {K : ℝ}
    (hl : ∀ p : Plane, ‖p‖ = 1 → ∀ v, ‖v‖ ≤ K * ‖M p v‖) :
    ∃ y, L y + H = 0 ∧ ‖y‖ ≤ K * ‖H‖ := by
  obtain ⟨p,hp,a,_,he⟩ := h
  have hi : Function.Injective (M p) := by
    intro x y he
    have hu := hl p hp (x-y)
    rw [map_sub,he,sub_self,norm_zero,mul_zero] at hu
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hu (norm_nonneg _)))
  obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi (-H)
  refine ⟨y,?_,by simpa only [hy,norm_neg] using hl p hp y⟩
  ext i
  rw [Pi.add_apply,he,hy,Pi.neg_apply,Pi.zero_apply]
  split
  · exact neg_add_cancel _
  · rename_i h
    simp [hh i (le_of_not_gt h)]

variable {d : FlatCollar} {η : ℝ} {s : Plane → ℝ} {L : Plane → Mat} {H : Plane → Vec}
  {M : Plane → Plane → Mat} (hv : d.Valid) (c : Shell d)
  (h : Block d η s L H M) (hη : 0 < η)

include hv c h hη

theorem Block.bounds :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ ε > 0, ∀ x ∈ Icc 0 ε, ∀ t,
      (∀ v, |s (x,t)| * ‖v‖ ≤ C * ‖L (x,t) v‖) ∧
      ∃ y, L (x,t) y + H (x,t) = 0 ∧ ‖y‖ ≤ C * ‖H (x,t)‖ := by
  obtain ⟨K,hK,ε,hε,hb⟩ := uniform_inverse hv c h.continuous h.join
  obtain ⟨D,hD,hs⟩ := h.turns.bound_one hv.length
  refine ⟨K * D,one_le_mul_of_one_le_of_one_le hK hD,min η ε,lt_min hη hε,fun x hx t => ?_⟩
  have hx' : x ∈ Icc 0 η := ⟨hx.1,hx.2.trans (min_le_left _ _)⟩
  obtain ⟨b,hb',he⟩ := (h.period x hx').exists_mem_Ico₀ hv.length t
  have hl : ∀ p : Plane, ‖p‖ = 1 → ∀ v, ‖v‖ ≤ K * ‖M (x,t) p v‖ := by
    change M (x,t) = M (x,b) at he
    rw [he]
    exact hb x ⟨hx.1,hx.2.trans (min_le_right _ _)⟩ b (Ico_subset_Icc_self hb')
  have hp := h.scaled (x,t) hx'
  refine ⟨scaled_lower hp hD (by simpa using hs x hx' t) hK hl,?_⟩
  obtain ⟨y,hy,hy'⟩ := scaled_preimage hp (h.last (x,t) hx') hl
  exact ⟨y,hy,hy'.trans (mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (zero_le_one.trans hK) hD) (norm_nonneg _))⟩

end QS.FrontierOrbit
