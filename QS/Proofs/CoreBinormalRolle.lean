module

public import QS.Proofs.CoreBinormalAction
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! A differentiated return equation. Take spatial derivatives of the height
of the action, then apply Rolle in the time variable. No integral of a
differentiated orbit is needed. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

variable {G J : ℝ × E3 → ℝ}

@[expose] noncomputable def part (v : ℝ × E3) (G : ℝ × E3 → ℝ) (z : ℝ × E3) :=
  fderiv ℝ G z v

theorem part_smooth (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U)) (v : ℝ × E3) :
    ContDiffOn ℝ ∞ (part v G) (univ ×ˢ U) :=
  (hG.fderiv_of_isOpen (isOpen_univ.prod hU) (by simp)).clm_apply contDiffOn_const

theorem part_fixed (hg : DifferentiableAt ℝ G (t,x)) (v : E3) :
    part (0,v) G (t,x) = dd v (fun y => G (t,y)) x := by
  have ha := hg.hasFDerivAt.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  change _ = fderiv ℝ (G ∘ (fun y => (t,y))) x v
  rw [ha.fderiv]
  rfl

theorem part_time (hg : DifferentiableAt ℝ G (t,x)) :
    HasDerivAt (fun r => G (r,x)) (part (1,0) G (t,x)) t :=
  hg.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t x))

theorem part_swap {z : ℝ × E3} (hg : ContDiffAt ℝ ∞ G z) (u v : ℝ × E3) :
    part u (part v G) z = part v (part u G) z := by
  have hd := (hg.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have he (a b : ℝ × E3) : part a (part b G) z = fderiv ℝ (fderiv ℝ G) z a b := by
    unfold part
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [he, he]
  exact hg.isSymmSndFDerivAt (by simp) _ _

theorem spatial_time (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G (univ ×ˢ U))
    (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U)) (hx : x ∈ U) (t : ℝ) (l : List E3)
    (he : EqOn (part (1,0) G) J (univ ×ˢ U)) :
    HasDerivAt (fun r => ds l (fun y => G (r,y)) x) (ds l (fun y => J (t,y)) x) t := by
  have hD : IsOpen ((univ : Set ℝ) ×ˢ U) := isOpen_univ.prod hU
  have hmem (r : ℝ) (y : E3) (hy : y ∈ U) : (r,y) ∈ univ ×ˢ U :=
    mk_mem_prod (mem_univ _) hy
  induction l using List.reverseRecOn generalizing G J with
  | nil =>
    have hh := part_time ((hG.contDiffAt (hD.mem_nhds (hmem t x hx))).differentiableAt (by simp))
    rw [he (hmem t x hx)] at hh
    exact hh
  | append_singleton l v ih =>
    have he' : EqOn (part (1,0) (part (0,v) G)) (part (0,v) J) (univ ×ˢ U) := by
      intro z hz
      have hm := hD.mem_nhds hz
      rw [part_swap (hG.contDiffAt hm)]
      exact congrArg (fun m => m (0,v)) ((he.eventuallyEq_of_mem hm).fderiv_eq (𝕜 := ℝ))
    have hmove (F : ℝ × E3 → ℝ) (hF : ContDiffOn ℝ ∞ F (univ ×ˢ U)) (r : ℝ) :
        ds l (fun y => part (0,v) F (r,y)) x =
          ds (l ++ [v]) (fun y => F (r,y)) x := by
      rw [ds_append]
      apply Filter.EventuallyEq.eq_of_nhds
      apply ds_congr
      filter_upwards [hU.mem_nhds hx] with y hy
      exact part_fixed ((hF.contDiffAt (hD.mem_nhds (hmem r y hy))).differentiableAt (by simp)) v
    have hh := ih (part_smooth hU hG (0,v)) (part_smooth hU hJ (0,v)) he'
    rw [hmove J hJ t, show (fun r => ds l (fun y => part (0,v) G (r,y)) x) =
      (fun r => ds (l ++ [v]) (fun y => G (r,y)) x) from funext (hmove G hG)] at hh
    exact hh

theorem height_rolle (ha : IsFreeCircleAction U Φ K) (hU : IsOpen U) (hx : x ∈ U)
    (o e : E3) (l : List E3) :
    ∃ t ∈ Icc 0 (2 * Real.pi), ds l (fun y => proj e K (Φ t y)) x = 0 := by
  let G := height o e ∘ Function.uncurry Φ
  let J := proj e K ∘ Function.uncurry Φ
  let F := fun t => ds l (fun y => G (t,y)) x
  let D := fun t => ds l (fun y => J (t,y)) x
  have hG : ContDiffOn ℝ ∞ G (univ ×ˢ U) := (height_smooth o e).comp_contDiffOn ha.smooth
  have hJ : ContDiffOn ℝ ∞ J (univ ×ˢ U) := (proj_smooth ha.generator_smooth e).comp ha.smooth (by
    rintro ⟨t, y⟩ hy
    rw [← ha.image_eq t]
    exact ⟨y, hy.2, rfl⟩)
  have he : EqOn (part (1,0) G) J (univ ×ˢ U) := by
    rintro ⟨t, y⟩ hy
    have hd := (hG.contDiffAt ((isOpen_univ.prod hU).mem_nhds hy)).differentiableAt (by simp)
    have hh := ((height_smooth o e).differentiable (by simp) (Φ t y)).hasFDerivAt.comp_hasDerivAt t
      (ha.velocity y hy.2 t)
    rw [height_d] at hh
    exact (part_time hd).unique hh
  have hh (t : ℝ) : HasDerivAt F (D t) t := spatial_time hU hG hJ hx t l he
  have hper : F 0 = F (2 * Real.pi) := by
    unfold F
    apply Filter.EventuallyEq.eq_of_nhds
    apply ds_congr
    filter_upwards [hU.mem_nhds hx] with y hy
    change height o e (Φ 0 y) = height o e (Φ (2 * Real.pi) y)
    rw [ha.zero y hy, (ha.free y hy _).mpr ⟨1, by simp⟩]
  obtain ⟨t, ht, hz⟩ := exists_hasDerivAt_eq_zero (f' := D) (by positivity)
    (fun t _ => (hh t).continuousAt.continuousWithinAt) hper (fun t _ => hh t)
  exact ⟨t, Ioo_subset_Icc_self ht, hz⟩

end QS.CoreBinormal
