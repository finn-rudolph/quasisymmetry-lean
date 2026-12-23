module

public import QS.Proofs.CoreVariationBound
public import QS.Proofs.CoreVariationCommute
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Normed.Group.Bounded

/-! Normalized limits for the rank-one estimates. An ultrafilter selects a single
convergent subnet simultaneously for all bounded scalar components. Its points are pairs
of a spatial point and a real multiplier. No regularity of the multiplier is assumed. -/

public section

namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

/-- `v` is held fixed, including in iterated derivatives. -/
@[expose] noncomputable def dd (v : E3) (f : E3 → ℝ) (z : E3) := fderiv ℝ f z v

@[expose] noncomputable def ds : List E3 → (E3 → ℝ) → (E3 → ℝ)
  | [], f => f
  | v :: l, f => dd v (ds l f)

@[expose] noncomputable def unitVec (i : Fin 3) : E3 := EuclideanSpace.single i 1

variable {W : Set E3} {x : E3} {f g : E3 → ℝ}

theorem ds_append (l k : List E3) (f : E3 → ℝ) : ds (l ++ k) f = ds l (ds k f) := by
  induction l <;> simp_all [ds]

theorem ds_pds (l : List (Fin 3)) (f : E3 → ℝ) : ds (l.map unitVec) f = pds l f := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, ds, ih]; rfl

theorem ds_congr {f g : E3 → ℝ} (h : f =ᶠ[𝓝 x] g) (l : List E3) :
    ds l f =ᶠ[𝓝 x] ds l g := by
  induction l with
  | nil => exact h
  | cons v l ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [ds, dd, hy]

theorem smooth_dd (hf : ContDiffAt ℝ ∞ f x) (v : E3) : ContDiffAt ℝ ∞ (dd v f) x :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem smooth_ds (hf : ContDiffAt ℝ ∞ f x) (l : List E3) : ContDiffAt ℝ ∞ (ds l f) x := by
  induction l with
  | nil => exact hf
  | cons v l ih => exact smooth_dd ih v

theorem ds_perm (hW : IsOpen W) (hx : x ∈ W) (hf : ContDiffOn ℝ ∞ f W)
    {l k : List E3} (h : l.Perm k) : ds l f =ᶠ[𝓝 x] ds k f := by
  induction h with
  | nil => exact .rfl
  | cons v _ ih => exact ds_congr ih [v]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | swap v w l =>
    filter_upwards [hW.mem_nhds hx] with y hy
    have hs := smooth_ds (hf.contDiffAt (hW.mem_nhds hy)) l
    have hd := (hs.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
    have h2 (a b : E3) : dd a (dd b (ds l f)) y =
        fderiv ℝ (fderiv ℝ (ds l f)) y a b := by
      change fderiv ℝ (fun z => fderiv ℝ (ds l f) z b) y a = _
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [ds, ds, ds, ds, h2, h2]
    exact hs.isSymmSndFDerivAt (by simp) _ _

theorem dd_sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ)
    (h : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) (v : E3) :
    dd v (fun y => ∑ k ∈ s, F k y) x = ∑ k ∈ s, dd v (F k) x := by
  simp only [dd, fderiv_fun_sum h, sum_apply]

theorem smooth_ds_on (hW : IsOpen W) (hf : ContDiffOn ℝ ∞ f W) (l : List E3) :
    ContDiffOn ℝ ∞ (ds l f) W :=
  fun _ hx => (smooth_ds (hf.contDiffAt (hW.mem_nhds hx)) l).contDiffWithinAt

theorem ds_add (hW : IsOpen W) (hx : x ∈ W)
    (hf : ContDiffOn ℝ ∞ f W) (hg : ContDiffOn ℝ ∞ g W) (l : List E3) :
    ds l (fun y => f y + g y) =ᶠ[𝓝 x] fun y => ds l f y + ds l g y := by
  induction l with
  | nil => exact .rfl
  | cons v l ih =>
    refine (ds_congr ih [v]).trans ?_
    filter_upwards [hW.mem_nhds hx] with y hy
    have df := differentiableAt_of_contDiffOn hW (smooth_ds_on hW hf l) hy
    have dg := differentiableAt_of_contDiffOn hW (smooth_ds_on hW hg l) hy
    simp only [ds, dd, fderiv_fun_add df dg, add_apply]

theorem ds_sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ)
    (hW : IsOpen W) (hx : x ∈ W) (h : ∀ i ∈ s, ContDiffOn ℝ ∞ (F i) W)
    (l : List E3) :
    ds l (fun y => ∑ i ∈ s, F i y) =ᶠ[𝓝 x] fun y => ∑ i ∈ s, ds l (F i) y := by
  induction l with
  | nil => exact .rfl
  | cons v l ih =>
    refine (ds_congr ih [v]).trans ?_
    filter_upwards [hW.mem_nhds hx] with y hy
    exact dd_sum s (fun i => ds l (F i)) (fun i hi =>
      differentiableAt_of_contDiffOn hW (smooth_ds_on hW (h i hi) l) hy) v

theorem dd_mul (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E3) :
    dd v (fun y => f y * g y) x = dd v f x * g x + f x * dd v g x := by
  simp only [dd, fderiv_fun_mul hf hg, add_apply, smul_apply, smul_eq_mul]
  ring

/-- A normalized limit at x. -/
structure Scan (x : E3) where
  u : Ultrafilter (E3 × ℝ)
  near : Tendsto Prod.fst (u : Filter (E3 × ℝ)) (𝓝 x)

namespace Scan

@[expose] def Reads (P : Scan x) (f : E3 → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun z => z.2 * f z.1) (P.u : Filter (E3 × ℝ)) (𝓝 a)

@[expose] noncomputable def val (P : Scan x) (f : E3 → ℝ) :=
  limUnder (P.u : Filter (E3 × ℝ)) (fun z => z.2 * f z.1)

@[expose] def Bounded (P : Scan x) (f : E3 → ℝ) := P.Reads f (P.val f)

variable {P : Scan x} {a b : ℝ}

theorem Reads.unique (ha : P.Reads f a) (hb : P.Reads f b) : a = b :=
  tendsto_nhds_unique ha hb

theorem Reads.eq (h : P.Reads f a) : P.val f = a := Tendsto.limUnder_eq h

theorem Reads.bd (h : P.Reads f a) : P.Bounded f := by
  unfold Bounded
  rw [h.eq]
  exact h

theorem Reads.congr (h : P.Reads f a) (hfg : f =ᶠ[𝓝 x] g) : P.Reads g a := by
  apply Tendsto.congr' _ h
  filter_upwards [P.near.eventually hfg] with z hz
  exact congrArg (z.2 * ·) hz

theorem Reads.add (hf : P.Reads f a) (hg : P.Reads g b) :
    P.Reads (fun y => f y + g y) (a + b) := by
  simpa only [Reads, mul_add] using (Tendsto.add hf hg)

theorem Reads.sub (hf : P.Reads f a) (hg : P.Reads g b) :
    P.Reads (fun y => f y - g y) (a - b) := by
  simpa only [Reads, mul_sub] using (Tendsto.sub hf hg)

theorem Reads.mul (hf : P.Reads f a) (hg : ContinuousAt g x) :
    P.Reads (fun y => g y * f y) (g x * a) := by
  refine Tendsto.congr' ?_ ((hg.tendsto.comp P.near).mul hf)
  filter_upwards with z
  simp only [Function.comp_apply]
  ring

theorem Reads.scale (hf : P.Reads f a) (c : ℝ) :
    P.Reads (fun y => c * f y) (c * a) := hf.mul continuousAt_const

theorem reads_zero (P : Scan x) : P.Reads (fun _ => 0) 0 := by
  simp only [Reads, mul_zero]
  exact tendsto_const_nhds

theorem reads_sum {ι : Type*} (s : Finset ι) (F : ι → E3 → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ s, P.Reads (F i) (A i)) :
    P.Reads (fun y => ∑ i ∈ s, F i y) (∑ i ∈ s, A i) := by
  unfold Reads
  simp only [Finset.mul_sum]
  exact tendsto_finsetSum s h

theorem bounded_of_le {C : ℝ}
    (h : ∀ᶠ z in (P.u : Filter (E3 × ℝ)), |z.2 * f z.1| ≤ C) : P.Bounded f := by
  let F := fun z : E3 × ℝ => z.2 * f z.1
  have hm : Icc (-C) C ∈ Ultrafilter.map F P.u := by
    change ∀ᶠ z in (P.u : Filter (E3 × ℝ)), F z ∈ Icc (-C) C
    exact h.mono fun _ hz => abs_le.mp hz
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at ha
  exact Reads.bd (P := P) (f := f) (a := a) ha

theorem Reads.squeeze (hf : P.Reads f 0) {C : ℝ}
    (h : ∀ᶠ z in (P.u : Filter (E3 × ℝ)), |z.2 * g z.1| ≤ C * |z.2 * f z.1|) :
    P.Reads g 0 := by
  have ht : Tendsto (fun z => C * |z.2 * f z.1|) (P.u : Filter (E3 × ℝ)) (𝓝 0) := by
    simpa only [abs_zero, mul_zero] using (Tendsto.abs hf).const_mul C
  exact Tendsto.squeeze' (by simpa using ht.neg) ht
    (h.mono fun _ hh => (abs_le.mp hh).1) (h.mono fun _ hh => (abs_le.mp hh).2)

theorem Reads.of_le (hf : P.Reads f 0) {C : ℝ} (h : ∀ᶠ y in 𝓝 x, |g y| ≤ C * |f y|) :
    P.Reads g 0 := by
  apply hf.squeeze (C := C)
  filter_upwards [P.near.eventually h] with z hz
  rw [abs_mul, abs_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left hz (abs_nonneg _)

end Scan
end QS.CoreBinormal
