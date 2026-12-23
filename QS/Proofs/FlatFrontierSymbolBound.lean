module

public import QS.Proofs.FlatFrontierFull
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Coefficient bounds from smoothness on the compact disk and periodicity in the meridional
angle. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierRows FrontierStrip
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε L : ℝ} {a : ℂ × Plane → E} (h : Symbol ε L disk a) (he : 0 < ε) (hl : 0 < L)

theorem zero_disk : (0 : ℂ) ∈ disk := by simp [disk]

include h he hl

theorem symbol_pair :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ disk, ∀ y : Plane, y.1 ∈ Icc 0 ε →
      ‖a (t,y)‖ ≤ C ∧ ‖chartX (fun z => a (t,z)) y‖ ≤ C := by
  obtain ⟨K,hK⟩ := family_periodic he hl (isCompact_closedBall _ _) h.smooth h.step 1
  refine ⟨max 1 K,le_max_left _ _,fun t ht y hy => ⟨?_,?_⟩⟩
  · have h₀ := hK t ht y hy 0 (by decide)
    rw [norm_iteratedFDeriv_zero] at h₀
    exact h₀.trans (le_max_right _ _)
  · have h₁ := hK t ht y hy 1 le_rfl
    rw [norm_iteratedFDeriv_one] at h₁
    rw [chartX_eq ((h.slice ht hy).differentiableAt (by simp))]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    simpa [Prod.norm_def] using h₁.trans (le_max_right 1 _)

omit he in
theorem symbol_restrict {x : ℝ} (hx : x ∈ Icc 0 ε) (m : ℝ) :
    ∃ b ∈ Icc 0 L, ∀ t ∈ disk, a (t,x,m) = a (t,x,b) := by
  have hp : Function.Periodic (fun z (t : disk) => a (t.1,x,z)) L := by
    intro z
    funext t
    simpa using h.step t t.2 (x,z) hx
  obtain ⟨b,hb,he⟩ := hp.exists_mem_Ico₀ hl m
  exact ⟨b,Ico_subset_Icc_self hb,fun t ht => congrFun he ⟨t,ht⟩⟩

omit he in
theorem symbol_lip :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t ∈ disk, ∀ y : Plane, y.1 ∈ Icc 0 ε →
      ‖a (0,y)-a (t,y)‖ ≤ C * ‖t‖ := by
  let S := disk ×ˢ (Icc 0 ε ×ˢ Icc 0 L)
  have hc : IsCompact S := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hd : ContinuousOn (fderiv ℝ a) S :=
    fun z hz => ((h.smooth _ hz.1 _ hz.2.1).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := hc.exists_bound_of_continuousOn hd
  refine ⟨max 1 K,le_max_left _ _,fun t ht ⟨x,m⟩ hx => ?_⟩
  obtain ⟨b,hb,hb'⟩ := symbol_restrict h hl hx m
  rw [hb' _ zero_disk,hb' _ ht]
  have hs : Convex ℝ S := (convex_closedBall _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))
  have hm := hs.norm_image_sub_le_of_norm_fderiv_le (f := a) (𝕜 := ℝ)
    (fun z (hz : z ∈ S) => (h.smooth z.1 hz.1 z.2 hz.2.1).differentiableAt (by simp))
    (fun z hz => (hK z hz).trans (le_max_right 1 _))
    (show (t,x,b) ∈ S from ⟨ht,hx,hb⟩)
    (show (0,x,b) ∈ S from ⟨zero_disk,hx,hb⟩)
  simpa [Prod.norm_def] using hm

theorem symbol_small {d : FlatCollar} (q : FrontierSeq.Sample d)
    (h0 : ∀ t ∈ disk, ∀ m : ℝ, a (t,0,m) = 0) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in atTop, ∀ m, ‖a (freq (q.n i),q.x i,m)‖ ≤ δ := by
  have hc : IsCompact (disk ×ˢ Icc 0 L) := (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨s,hs,hh⟩ := tube hc (p := fun z => ‖a (z.2.1,z.1,z.2.2)‖ ≤ δ) (by
    rintro ⟨t,m⟩ ⟨ht,_⟩
    have hu : ContinuousAt (fun z : ℝ × ℂ × ℝ => ‖a (z.2.1,z.1,z.2.2)‖) (0,t,m) :=
      ((h.smooth _ ht (0,m) ⟨le_rfl,he.le⟩).continuousAt.comp (f := fun z : ℝ × ℂ × ℝ => (z.2.1,z.1,z.2.2))
        (continuousAt_snd.fst.prodMk (continuousAt_fst.prodMk continuousAt_snd.snd))).norm
    exact hu.eventually (ge_mem_nhds (by simpa [h0 t ht] using hd)))
  filter_upwards [q.levels he,q.levels hs] with i hi hi' m
  obtain ⟨b,hb,he'⟩ := symbol_restrict h hl hi m
  rw [he' _ (freq_disk (q.ne i))]
  exact hh _ hi' (freq (q.n i),b) ⟨freq_disk (q.ne i),hb⟩

end QS.FrontierOrbit
