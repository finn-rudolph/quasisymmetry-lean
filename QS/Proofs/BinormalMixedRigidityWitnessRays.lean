module

public import QS.Proofs.CoreControlLeaf
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Compact

/-! Parabolic rays for an axisymmetric meridian. The solid and its boundary
use the same scale equation. On the boundary of the unit disk the auxiliary
term s⁴(1−|y|²) vanishes. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample Set Filter Topology Real
open scoped ContDiff

noncomputable section

def weighted (A : Axi) (u z : ℝ) :=
  2*u * A.Pv (1+u) z + z * A.Zv (1+u) z

structure Local (A : Axi) (r : ℝ) : Prop where
  good : A.Good
  zero : A.c0 1 = 0
  pos : 0 < r
  small : r^2 < 1
  slope : ∀ u z, 0 < u^2+z^2 → u^2+z^2 ≤ r^2 → 0 < weighted A u z
  mid : ∀ u, 0 < u → u < r → 4 * A.d0 (1+u)^2 ≤ u / (1+u)

structure Region (A : Axi) (r b : ℝ) : Prop extends Local A r where
  height : 0 < b
  boundary : A.IsBoundary r b

def size (y : ℝ × ℝ) := y.1^2 + y.2^2
def len (y : ℝ × ℝ) (s : ℝ) := (s^2 * y.1)^2 + (s*y.2)^2
def ray (y : ℝ × ℝ) (s : ℝ) : ℝ × ℝ := (1+s^2*y.1,s*y.2)

def trial (A : Axi) (y : ℝ × ℝ) (k s : ℝ) :=
  A.g (1+s^2*y.1) (s*y.2) + s^4*k

def trialD (A : Axi) (y : ℝ × ℝ) (k s : ℝ) :=
  2*s*y.1*A.Pv (1+s^2*y.1) (s*y.2) + y.2*A.Zv (1+s^2*y.1) (s*y.2) + 4*s^3*k

variable {A : Axi} {r b k s S : ℝ} {y : ℝ × ℝ}

theorem len_mono (h : 0 ≤ s) (hs : s ≤ S) : len y s ≤ len y S := by
  simp only [len,mul_pow]
  have h2 := pow_le_pow_left₀ h hs 2
  exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h2 2)
    (sq_nonneg _)) (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))

theorem len_pos (hy : 0 < size y) (hs : 0 < s) : 0 < len y s := by
  by_cases h : y.1 = 0
  · have hy' : 0 < y.2^2 := by simpa [size,h] using hy
    simpa [len,h,mul_pow] using mul_pos (pow_pos hs 2) hy'
  · unfold len; exact add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)

namespace Local

variable (h : Local A r)
include h

theorem qpos (hl : len y s ≤ r^2) : 0 < 1+s^2*y.1 :=
  Axi.one_add_pos_of_sq_le h.small (le_trans (le_add_of_nonneg_right (sq_nonneg _)) hl)

theorem deriv_trial (hl : len y s ≤ r^2) (k : ℝ) :
    HasDerivAt (trial A y k) (trialD A y k s) s := by
  have hi := hasDerivAt_id' s
  have ht : HasDerivAt (fun s => 1+s^2*y.1) (2*s*y.1) s :=
    ((((hi.pow 2).mul_const y.1).const_add 1)).congr_deriv (by norm_num)
  have hz : HasDerivAt (fun s => s*y.2) y.2 s := (hi.mul_const _).congr_deriv (by simp)
  exact ((LevelChart.hasDerivAt_g_comp h.good ht hz (h.qpos hl)).add
    ((hi.pow 4).mul_const k)).congr_deriv (by norm_num [trialD])

theorem speed_pos (hl : len y s ≤ r^2) (hs : 0 < s) (hk : 0 ≤ k)
    (hy : 0 < size y ∨ 0 < k) : 0 < trialD A y k s := by
  have he : s * trialD A y k s = weighted A (s^2*y.1) (s*y.2) + 4*s^4*k := by
    unfold trialD weighted
    ring
  apply pos_of_mul_pos_right _ hs.le
  rw [he]
  by_cases hp : 0 < size y
  · exact add_pos_of_pos_of_nonneg (h.slope _ _ (len_pos hp hs) hl) (by positivity)
  have hk' := hy.resolve_left hp
  unfold size at hp
  have h1 : y.1 = 0 := by nlinarith [sq_nonneg y.2]
  have h2 : y.2 = 0 := by nlinarith [sq_nonneg y.1]
  simp only [weighted,h1,h2,mul_zero,zero_mul,zero_add]
  positivity

theorem strict (hl : len y S ≤ r^2) (hk : 0 ≤ k)
    (hy : 0 < size y ∨ 0 < k) : StrictMonoOn (trial A y k) (Icc 0 S) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 S)
    (fun _ hs => (h.deriv_trial ((len_mono hs.1 hs.2).trans hl) k).continuousAt.continuousWithinAt)
    fun s hs => ?_
  rw [interior_Icc] at hs
  have hm := (len_mono hs.1.le hs.2.le).trans hl
  rw [(h.deriv_trial hm k).deriv]
  exact h.speed_pos hm hs.1 hk hy

theorem g_pos {u z : ℝ} (hp : 0 < u^2+z^2) (hl : u^2+z^2 ≤ r^2) : 0 < A.g (1+u) z := by
  have hm := h.strict (y := (u,z)) (S := 1) (by simpa [len] using hl) le_rfl (Or.inl hp)
  have := hm ⟨le_rfl,zero_le_one⟩ ⟨zero_le_one,le_rfl⟩ zero_lt_one
  simpa [trial,Axi.g_one_zero h.zero] using this

/-- A common positive upper label is available by compactness of the cutoff circle. -/
theorem region : ∃ b, Region A r b := by
  let C : Set (ℝ × ℝ) := {p | size p = r^2}
  have hC : IsCompact C := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_eq (show Continuous size by unfold size; fun_prop) continuous_const)
      ((Metric.isBounded_closedBall (x := (0:ℝ × ℝ)) (r := r)).subset ?_)
    intro p hp
    change p.1^2 + p.2^2 = r^2 at hp
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff]
    exact ⟨abs_le.mpr ⟨by nlinarith [h.pos,sq_nonneg p.2], by nlinarith [h.pos,sq_nonneg p.2]⟩,
      abs_le.mpr ⟨by nlinarith [h.pos,sq_nonneg p.1], by nlinarith [h.pos,sq_nonneg p.1]⟩⟩
  have hne : C.Nonempty := ⟨(r,0),by simp [C,size]⟩
  have hg : ContinuousOn (fun p : ℝ × ℝ => A.g (1+p.1) p.2) C := by
    refine (Axi.contDiffOn_g h.good).continuousOn.comp
      (show ContinuousOn (fun p : ℝ × ℝ => (1+p.1,p.2)) C by fun_prop) fun p hp => ?_
    exact Axi.one_add_pos_of_sq_le h.small
      (le_trans (le_add_of_nonneg_right (sq_nonneg p.2)) (le_of_eq hp))
  obtain ⟨p,hp,hm⟩ := hC.exists_isMinOn hne hg
  have he : p.1^2 + p.2^2 = r^2 := hp
  exact ⟨_,h,h.g_pos (by rw [he]; exact pow_pos h.pos _) he.le,fun u z hu => isMinOn_iff.mp hm (u,z) hu⟩

end Local

end
end QS.BinormalMixedRigidityWitness
