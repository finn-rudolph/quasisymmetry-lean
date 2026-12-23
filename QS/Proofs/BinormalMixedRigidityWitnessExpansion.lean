module

public import QS.Proofs.BinormalMixedRigidityWitnessField
public import QS.Lib.RankGaugePlane
import QS.Proofs.PrimitiveRankProfile
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! Smooth Taylor factors in squared radius for the meridian filling and disk jets. -/

public section

namespace QS.BinormalMixedRigidityWitness

open CoreExample RankDisk.Gauge Set Filter Topology
open scoped ContDiff

private theorem quadratic {f g : ℝ → ℝ} {a b c : ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (h0 : f 1 = a) (h1 : g 1 = b)
    (hd : ∀ t, 0 < t → HasDerivAt f (g t) t) (h2 : HasDerivAt g c 1) :
    ∃ F : ℝ → ℝ, Smooth F ∧ F 0 = c/2 ∧
      ∀ᶠ u in 𝓝 0, f (1+u) = a + b*u + u^2 * F u := by
  let V := Ioo (-(1:ℝ)) 1
  have hV : V ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds ⟨neg_one_lt_zero,one_pos⟩
  have hp : ∀ u ∈ V, 0 < 1 + u := fun _ hu => by linarith [hu.1]
  have hs : ContDiffOn ℝ ∞ (fun u : ℝ => f (1+u) - a) V :=
    (hf.comp (contDiffOn_const.add contDiffOn_id) hp).sub contDiffOn_const
  obtain ⟨G,hG,hG0,he⟩ := PrimitiveRank.hadamard hs (by simp [h0])
  have hd' (u : ℝ) (hu : u ∈ V) : HasDerivAt (fun u => f (1+u) - a) (g (1+u)) u :=
    (((hd _ (hp u hu)).comp u ((hasDerivAt_id' u).const_add 1)).sub_const a).congr_deriv
      (by simp)
  have hG' (u : ℝ) (hu : u ∈ V) : HasDerivAt G (deriv G u) u :=
    ((hG.contDiffAt (isOpen_Ioo.mem_nhds hu)).differentiableAt (by simp)).hasDerivAt
  have h0V : (0:ℝ) ∈ V := mem_of_mem_nhds hV
  rw [(hd' _ h0V).deriv, add_zero,h1] at hG0
  have hde : (fun u => g (1+u)) =ᶠ[𝓝 0] fun u => G u + u * deriv G u := by
    filter_upwards [hV] with u hu
    have heq : (fun x => f (1+x) - a) =ᶠ[𝓝 u] fun x => x * G x :=
      eventually_of_mem (isOpen_Ioo.mem_nhds hu) he
    simpa using (hd' u hu).unique
      (((hasDerivAt_id' u).mul (hG' u hu)).congr_of_eventuallyEq heq)
  have hdd := (((hG.deriv_of_isOpen isOpen_Ioo (m := ∞) (by simp)).contDiffAt hV).differentiableAt
    (by simp)).hasDerivAt
  have h2' : HasDerivAt g c (1+(0:ℝ)) := by simpa
  have hc := (h2'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)).unique
    (((hG' 0 h0V).add ((hasDerivAt_id' (0:ℝ)).mul hdd)).congr_of_eventuallyEq hde)
  obtain ⟨F,hF,hF0,hFe⟩ := PrimitiveRank.hadamard (hG.sub (contDiffOn_const (c := b)))
    (by simp [hG0])
  refine ⟨F,eventually_of_mem hV fun u hu => hF.contDiffAt (isOpen_Ioo.mem_nhds hu),?_,?_⟩
  · rw [hF0, ((hG' _ h0V).sub_const b).deriv]
    simp only [one_mul,mul_one,zero_mul,add_zero] at hc
    linarith
  · filter_upwards [hV] with u hu
    linear_combination he u hu + u * hFe u hu

theorem c0_expansion :
    ∃ F : ℝ → ℝ, Smooth F ∧ F 0 = 1/8 ∧ ∀ᶠ u in 𝓝 0, mix.c0 (1+u) = u^2 * F u := by
  have hh := (good.d_deriv 1 one_pos).1
  rw [e0] at hh
  simpa only [zero_mul, zero_add, show (1:ℝ)/4/2 = 1/8 by norm_num] using
    quadratic good.c_smooth.1 c0 d0 (fun t ht => (good.c_deriv t ht).1) hh

theorem c1_expansion :
    ∃ F : ℝ → ℝ, Smooth F ∧ F 0 = -3/4 ∧
      ∀ᶠ u in 𝓝 0, mix.c1 (1+u) = 1/2*u + u^2 * F u := by
  have hh := (good.d_deriv 1 one_pos).2.1
  rw [e1] at hh
  simpa only [zero_add, show (-3:ℝ)/2/2 = -3/4 by norm_num] using
    quadratic good.c_smooth.2.1 c1 d1 (fun t ht => (good.c_deriv t ht).2.1) hh

theorem d0_expansion :
    ∃ F : ℝ → ℝ, Smooth F ∧ F 0 = -1/8 ∧
      ∀ᶠ u in 𝓝 0, mix.d0 (1+u) = 1/4*u + u^2 * F u := by
  have hd : HasDerivAt mix.e0 (-1/4) 1 := by
    have he : mix.e0 =ᶠ[𝓝 1] fun t => 1/4 - mix.c1 t / (2*t) := by
      filter_upwards [Ioi_mem_nhds one_pos] with t ht
      have h := gs.gs0 t ht
      have ht' : 0 < t := ht
      field_simp
      linarith
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    exact ((((good.c_deriv 1 one_pos).2.1.div ((hasDerivAt_id' (1:ℝ)).const_mul 2)
      (by norm_num)).const_sub (1/4))).congr_deriv (by norm_num [c1,d1])
  simpa only [zero_add, show (-1:ℝ)/4/2 = -1/8 by norm_num] using
    quadratic good.d_smooth.1 d0 e0 (fun t ht => (good.d_deriv t ht).1) hd

theorem d1_expansion :
    ∃ F : ℝ → ℝ, Smooth F ∧ F 0 = -3/2 ∧
      ∀ᶠ u in 𝓝 0, mix.d1 (1+u) = 1/2 + u * F u := by
  have hs : ContDiffOn ℝ ∞ (fun u : ℝ => mix.d1 (1+u) - 1/2) (Ioo (-1) 1) :=
    (good.d_smooth.2.1.comp (contDiffOn_const.add contDiffOn_id)
      (fun u hu => show 0 < 1 + u by linarith [hu.1])).sub contDiffOn_const
  obtain ⟨G,hG,hG0,he⟩ := PrimitiveRank.hadamard hs (by simp [d1])
  have hV : Ioo (-(1:ℝ)) 1 ∈ 𝓝 (0:ℝ) := isOpen_Ioo.mem_nhds ⟨neg_one_lt_zero,one_pos⟩
  refine ⟨G,eventually_of_mem hV fun _ hu => hG.contDiffAt (isOpen_Ioo.mem_nhds hu),?_,?_⟩
  · have hd := (good.d_deriv (1+0) (by norm_num)).2.1
    rw [hG0]
    simpa [Function.comp_def,e1] using
      ((hd.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)).sub_const (1/2)).deriv
  · filter_upwards [hV] with u hu
    linarith [he u hu]

end QS.BinormalMixedRigidityWitness
