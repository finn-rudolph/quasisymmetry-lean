module

public import QS.Proofs.CoreBinormalRolle
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! A spatial chain rule with time as a smooth parameter. The time can
be chosen separately at each sample, after the differentiation. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

variable {V : Set E3} {G : ℝ × E3 → ℝ}

@[expose] noncomputable def pull (Φ : ℝ → E3 → E3) (G : ℝ × E3 → ℝ)
    (f : E3 → ℝ) (t : ℝ) (y : E3) := G (t,y) * f (Φ t y)

@[expose] noncomputable def factor (Φ : ℝ → E3 → E3) (G : ℝ × E3 → ℝ) (v : E3)
    (i : Fin 3) (z : ℝ × E3) := G z * (fderiv ℝ (Function.uncurry Φ) z (0,v)) i

structure Family (V W : Set E3) (Φ : ℝ → E3 → E3) : Prop where
  op : IsOpen V
  target : IsOpen W
  smooth : ContDiffOn ℝ ∞ (Function.uncurry Φ) (univ ×ˢ V)
  maps : ∀ t, MapsTo (Φ t) V W

namespace Family

variable (H : Family V W Φ)
include H

theorem at_pair (hx : x ∈ V) (t : ℝ) : ContDiffAt ℝ ∞ (Function.uncurry Φ) (t,x) :=
  H.smooth.contDiffAt ((isOpen_univ.prod H.op).mem_nhds (mk_mem_prod (mem_univ _) hx))

theorem at_fixed (hx : x ∈ V) (t : ℝ) : ContDiffAt ℝ ∞ (Φ t) x :=
  (H.at_pair hx t).comp x (contDiffAt_const.prodMk contDiffAt_id)

theorem fixed_deriv (hx : x ∈ V) (t : ℝ) (v : E3) :
    fderiv ℝ (Function.uncurry Φ) (t,x) (0,v) = fderiv ℝ (Φ t) x v := by
  have hh := ((H.at_pair hx t).differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t x)
  exact congrArg (fun m => m v) hh.fderiv.symm

theorem pull_smooth (hg : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (hf : ContDiffOn ℝ ∞ f W) (t : ℝ) :
    ContDiffOn ℝ ∞ (pull Φ G f t) V := by
  have hs : ContDiffOn ℝ ∞ (fun y => G (t,y)) V :=
    hg.comp (contDiffOn_const.prodMk contDiffOn_id) (fun y hy => ⟨mem_univ _, hy⟩)
  exact hs.mul (hf.comp (fun _ hy => (H.at_fixed hy t).contDiffWithinAt) (H.maps t))

theorem factor_smooth (hg : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (v : E3) (i : Fin 3) :
    ContDiffOn ℝ ∞ (factor Φ G v i) (univ ×ˢ V) := by
  have hd := H.smooth.fderiv_of_isOpen (isOpen_univ.prod H.op) (m := ∞) (by simp)
  let L := fun z => fderiv ℝ (Function.uncurry Φ) z (0,v)
  have hs : ContDiffOn ℝ ∞ L (univ ×ˢ V) := hd.clm_apply contDiffOn_const
  exact hg.mul (contDiffOn_euclidean.1 hs i)

theorem pull_step (hx : x ∈ V) (hg : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (hf : ContDiffOn ℝ ∞ f W)
    (t : ℝ) (v : E3) :
    dd v (pull Φ G f t) x = pull Φ (part (0,v) G) f t x +
      ∑ i, pull Φ (factor Φ G v i) (pd i f) t x := by
  have hd := differentiableAt_of_contDiffOn H.target hf (H.maps t hx)
  have hp := (H.at_fixed hx t).differentiableAt (by simp)
  have hg' := (hg.contDiffAt ((isOpen_univ.prod H.op).mem_nhds (mk_mem_prod (mem_univ t) hx))
    ).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => G (t,y)) x :=
    hg'.comp x (differentiableAt_const _ |>.prodMk differentiableAt_id)
  change dd v (fun y => G (t,y) * (f ∘ Φ t) y) x = _
  rw [dd_mul hs (hd.comp x hp), pull, part_fixed hg']
  simp only [pull, factor, H.fixed_deriv hx, dd, fderiv_comp x hd hp,
    ContinuousLinearMap.comp_apply, Function.comp_apply]
  rw [fderiv_eq_sum_pd f, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (mul_assoc ..).symm

theorem expand (hx : x ∈ V) (hg : ContDiffOn ℝ ∞ G (univ ×ˢ V)) (hf : ContDiffOn ℝ ∞ f W)
    (t : ℝ) (v : E3) (l : List E3) :
    ds (l ++ [v]) (pull Φ G f t) x = ds l (pull Φ (part (0,v) G) f t) x +
      ∑ i, ds l (pull Φ (factor Φ G v i) (pd i f) t) x := by
  let F := fun i => pull Φ (factor Φ G v i) (pd i f) t
  have hs (i) (_ : i ∈ Finset.univ) : ContDiffOn ℝ ∞ (F i) V :=
    H.pull_smooth (H.factor_smooth hg v i) (contDiffOn_pd H.target hf i) t
  have he : ds [v] (pull Φ G f t) =ᶠ[𝓝 x]
      fun y => pull Φ (part (0,v) G) f t y + ∑ i, F i y :=
    eventually_of_mem (H.op.mem_nhds hx) fun _ hy => H.pull_step hy hg hf t v
  rw [ds_append, (ds_congr he l).eq_of_nhds, (ds_add H.op hx
    (H.pull_smooth (part_smooth H.op hg _) hf t) (ContDiffOn.sum hs) l).eq_of_nhds,
    (ds_sum Finset.univ F H.op hx hs l).eq_of_nhds]

end Family
end QS.CoreBinormal
