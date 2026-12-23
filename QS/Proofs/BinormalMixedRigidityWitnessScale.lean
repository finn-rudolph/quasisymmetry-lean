module

public import QS.Proofs.BinormalMixedRigidityWitnessRays
import QS.Proofs.CoreActionImplicit
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.Order.IntermediateValue

/-! Smooth scales for the solid and its levels. A single implicit equation on
the closed unit disk yields the meridian disk in the interior and a regular
parametrization of any smaller level on the circle. -/

@[expose] public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample Set Filter Topology Real
open scoped ContDiff

noncomputable section

def Root (A : Axi) (r t : ℝ) (y : ℝ × ℝ) (s : ℝ) :=
  0 < s ∧ len y s < r^2 ∧ trial A y (1-size y) s = t

def scale (A : Axi) (r t : ℝ) (y : ℝ × ℝ) :=
  Classical.epsilon (Root A r t y)

variable {A : Axi} {r b t s : ℝ} {y : ℝ × ℝ}

theorem on_boundary {u z : ℝ} (hr : 0 < r) (hp : 0 < u^2+z^2) :
    ∃ S, 0 < S ∧ (S^2*u)^2 + (S*z)^2 = r^2 := by
  let T := max 1 (r / √(u^2+z^2))
  have ht : 1 ≤ T := le_max_left _ _
  have ht0 : 0 < T := lt_of_lt_of_le one_pos ht
  have ht' : r ≤ T*√(u^2+z^2) := (div_le_iff₀ (sqrt_pos.mpr hp)).mp (le_max_right _ _)
  have hsq := pow_le_pow_left₀ hr.le ht' 2
  rw [mul_pow, sq_sqrt hp.le] at hsq
  have ge : r^2 ≤ (T^2*u)^2 + (T*z)^2 := by
    rw [mul_pow,mul_pow]
    have ht2 : T^2 ≤ (T^2)^2 := by nlinarith [one_le_pow₀ ht (n := 2),sq_nonneg (T^2-1)]
    nlinarith [mul_le_mul_of_nonneg_right ht2 (sq_nonneg u)]
  obtain ⟨S,hS,he⟩ := intermediate_value_Icc ht0.le
    (show ContinuousOn (fun S : ℝ => (S^2*u)^2+(S*z)^2) (Icc 0 T) by fun_prop)
    (show r^2 ∈ Icc ((0^2*u)^2 + (0*z)^2) ((T^2*u)^2+(T*z)^2) from
      ⟨by simpa using sq_nonneg r,ge⟩)
  refine ⟨S,hS.1.lt_of_ne ?_,he⟩
  rintro rfl
  norm_num at he
  exact (pow_pos hr 2).ne he

theorem Root.unique (h : Local A r) (hy : size y ≤ 1) {s' : ℝ}
    (hs : Root A r t y s) (hs' : Root A r t y s') : s = s' := by
  have hl : len y (max s s') ≤ r^2 := by
    rcases le_total s s' with hle|hle
    · rw [max_eq_right hle]; exact hs'.2.1.le
    · rw [max_eq_left hle]; exact hs.2.1.le
  have hp : 0 < size y ∨ 0 < 1-size y := by
    rcases lt_or_eq_of_le hy with l|l
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  exact (h.strict hl (sub_nonneg.mpr hy) hp).injOn
    ⟨hs.1.le,le_max_left _ _⟩ ⟨hs'.1.le,le_max_right _ _⟩ (hs.2.2.trans hs'.2.2.symm)

namespace Region

variable (h : Region A r b)
include h

theorem scale_spec (ht : t ∈ Ioc 0 b) (hy : size y ≤ 1) (hb : t < b ∨ size y < 1) :
    Root A r t y (scale A r t y) := by
  apply Classical.epsilon_spec
  by_cases hp : 0 < size y
  · obtain ⟨S,hS,hL⟩ := on_boundary h.pos hp
    have hL' : len y S = r^2 := hL
    have hgt : t < trial A y (1-size y) S := by
      have hbd := h.boundary _ _ hL
      unfold trial
      rcases hb with hb|hb
      · exact lt_add_of_lt_of_nonneg (hb.trans_le hbd)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hy))
      · exact lt_add_of_le_of_pos (ht.2.trans hbd)
          (mul_pos (by positivity) (sub_pos.mpr hb))
    have hzero : trial A y (1-size y) 0 = 0 := by simp [trial,Axi.g_one_zero h.zero]
    have hc : ContinuousOn (trial A y (1-size y)) (Icc 0 S) := fun _ hs =>
      (h.deriv_trial ((len_mono hs.1 hs.2).trans hL'.le) _).continuousAt.continuousWithinAt
    obtain ⟨s,hs,he⟩ := intermediate_value_Ioo hS.le hc
      (show t ∈ Ioo _ _ from ⟨by rw [hzero]; exact ht.1,hgt⟩)
    refine ⟨s, hs.1, ?_, he⟩
    have hsm : len y s < len y S := by
      simp only [len,mul_pow]
      have h2 := pow_lt_pow_left₀ hs.2 hs.1.le two_ne_zero
      have h4 := pow_lt_pow_left₀ h2 (sq_nonneg _) two_ne_zero
      by_cases h1 : y.1 = 0
      · have h2' : 0 < y.2^2 := by simpa [size,h1] using hp
        simpa [h1] using mul_lt_mul_of_pos_right h2 h2'
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_right h4 (by positivity))
          (mul_le_mul_of_nonneg_right h2.le (sq_nonneg _))
    exact hsm.trans_eq hL'
  · have ey : y = 0 := by
      unfold size at hp
      ext
      · change y.1 = 0
        nlinarith [sq_nonneg y.2]
      · change y.2 = 0
        nlinarith [sq_nonneg y.1]
    subst y
    refine ⟨√(√t), sqrt_pos.mpr (sqrt_pos.mpr ht.1), ?_, ?_⟩
    · simpa [len] using pow_pos h.pos 2
    · simp only [trial, size, Prod.fst_zero,Prod.snd_zero,mul_zero,add_zero,Axi.g_one_zero h.zero,
        zero_add, zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one]
      rw [show 4 = 2 * 2 by rfl,pow_mul,sq_sqrt (sqrt_nonneg _),sq_sqrt ht.1.le]

/-- At every point where the scale is needed, the selected root agrees
on the closed disk with a smooth local implicit function. -/
theorem smooth_scale (ht : t ∈ Ioc 0 b) (hy : size y ≤ 1) (hb : t < b ∨ size y < 1) :
    ContDiffWithinAt ℝ ∞ (scale A r t) {p | size p ≤ 1} y := by
  let O : Set ((ℝ × ℝ) × ℝ) := {p | 0 < p.2} ∩ {p | len p.1 p.2 < r^2}
  have ho : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt (by unfold len; fun_prop) continuous_const)
  let f (p : (ℝ × ℝ) × ℝ) := trial A p.1 (1-size p.1) p.2 - t
  have hf : ContDiffOn ℝ ∞ f O := by
    have hs : ContDiffOn ℝ ∞ (fun p : (ℝ × ℝ) × ℝ => ray p.1 p.2) O := by
      unfold ray; fun_prop
    have hg := (Axi.contDiffOn_g h.good).comp hs (fun _ hp => h.qpos hp.2.le)
    exact (hg.add (show ContDiffOn ℝ ∞
      (fun p : (ℝ × ℝ) × ℝ => p.2^4*(1-size p.1)) O by unfold size; fun_prop)).sub contDiffOn_const
  let s₀ := scale A r t y
  obtain ⟨hs,hl,he⟩ := h.scale_spec ht hy hb
  have hu : (y,s₀) ∈ O := ⟨hs,hl⟩
  have h0 : f (y,s₀) = 0 := sub_eq_zero.mpr he
  have hd : 0 < fderiv ℝ f (y,s₀) (0,1) := by
    rw [CoreAction.fderiv_apply_zero_one ((hf.contDiffAt (ho.mem_nhds hu)).differentiableAt
      (by simp)) ((h.deriv_trial hl.le (1-size y)).sub_const t)]
    apply h.speed_pos hl.le hs (sub_nonneg.mpr hy)
    by_cases hh : 0 < size y
    · exact Or.inl hh
    · exact Or.inr (by linarith)
  obtain ⟨ε,_,W,hW,hyW,τ,hτ,_,hτW,hbox⟩ := CoreAction.exists_implicit_root ho hf hu h0 hd
  have hev : ∀ᶠ p in 𝓝[{p | size p ≤ 1}] y, scale A r t p = τ p := by
    have hdom : ∀ᶠ p in 𝓝 y, t < b ∨ size p < 1 := by
      rcases hb with hb|hb
      · exact Eventually.of_forall fun _ => Or.inl hb
      · have hc : Continuous size := by unfold size; fun_prop
        exact (hc.continuousAt.eventually (gt_mem_nhds hb)).mono fun _ hp => Or.inr hp
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hyW),
      hdom.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with p hp hd hp'
    obtain ⟨hm,heq,_⟩ := hτW p hp
    obtain ⟨h1,h2⟩ := hbox p hp (τ p) hm
    exact Root.unique h.toLocal hp' (h.scale_spec ht hp' hd) ⟨h1,h2,sub_eq_zero.mp heq⟩
  exact (hτ.contDiffAt (hW.mem_nhds hyW)).contDiffWithinAt.congr_of_eventuallyEq hev
    (hev.self_of_nhdsWithin hy)

end Region
end
end QS.BinormalMixedRigidityWitness
