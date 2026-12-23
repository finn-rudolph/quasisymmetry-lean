module

public import QS.Lib.RankGaugeParabola
public import QS.Lib.RankGaugeArea
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Vertical translations and changes of length. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology
open scoped ContDiff

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem second_comp {f : E → ℝ} {G : Plane → E}
    (h : ∀ᶠ z in 𝓝 0, ContDiffAt ℝ ∞ f (G z))
    (hg : Smooth G) (hc : fderiv ℝ f (G 0) = 0) (d : ℝ) (u v : Plane) :
    part u (part v (fun z => d * f (G z))) 0 =
      d * fderiv ℝ (fderiv ℝ f) (G 0) (fderiv ℝ G 0 u) (fderiv ℝ G 0 v) := by
  have he : fderiv ℝ (fun z => d * f (G z)) =ᶠ[𝓝 0]
      fun z => d • (fderiv ℝ f (G z)).comp (fderiv ℝ G z) := by
    filter_upwards [hg,h] with z hz hf
    exact (((hf.differentiableAt (by simp)).hasFDerivAt.comp z
      (hz.differentiableAt (by simp)).hasFDerivAt).const_mul d).fderiv
  have hf := h.self_of_nhds
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have hm := ((hd.hasFDerivAt.comp 0 hg.diff.hasFDerivAt).clm_comp hg.der.diff.hasFDerivAt).const_smul d
  rw [part_part (f := fun z => d * f (G z)) (contDiffAt_const.mul (hf.comp 0 hg.zero)), he.fderiv_eq]
  have hh := hm.fderiv
  simp only [Function.comp_def, Pi.smul_def] at hh
  rw [hh]
  simp [hc]

/-- Hessian conditions in strength coordinates, before the final units. -/
structure Pivot (f : Plane → ℝ) : Prop where
  hx : 0 ≤ part X (part X f) 0
  hy : 0 ≤ part Y (part Y f) 0
  pos : 0 < part X (part X f) 0 ∨ 0 < part Y (part Y f) 0
  rank : part X (part X f) 0 * part Y (part Y f) 0 = part X (part Y f) 0 ^ 2

def change (a : ℝ) (s : ℝ → ℝ) (z : Plane) : Plane := (z.1, a*z.2 + s z.1)

variable {f : Plane → ℝ} {s : ℝ → ℝ} {a d : ℝ}

theorem change_zero (hs : s 0 = 0) (a : ℝ) : change a s 0 = 0 := by simp [change,hs]

theorem change_smooth (hs : Smooth s) (a : ℝ) : Smooth (change a s) := by
  have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually hs] with z hz
  exact contDiffAt_fst.prodMk ((contDiffAt_const.mul contDiffAt_snd).add
    (hz.comp z contDiffAt_fst))

theorem change_apply {z : Plane} (hs : DifferentiableAt ℝ s z.1) (a : ℝ) (v : Plane) :
    fderiv ℝ (change a s) z v = (v.1, a*v.2 + deriv s z.1 * v.1) := by
  have hd := hasFDerivAt_fst (𝕜 := ℝ) (p := z)
  have he := hd.prodMk (((hasFDerivAt_snd (𝕜 := ℝ) (p := z)).const_mul a).add
    (hs.hasFDerivAt.comp z hd))
  unfold change
  simp only [Function.comp_def, Pi.add_apply] at he
  rw [he.fderiv]
  simp [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

theorem change_jac (hs : Smooth s) (a : ℝ) :
    ∀ᶠ z in 𝓝 0, jac (change a s) z = a := by
  have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  filter_upwards [ht.eventually hs] with z hz
  unfold jac
  rw [change_apply (hz.differentiableAt (by simp)), change_apply (hz.differentiableAt (by simp))]
  simp [det,X,Y]

theorem y_change (hf : Smooth f) (hs : Smooth s) (hs0 : s 0 = 0) (d a : ℝ) :
    part Y (fun z => d * f (change a s z)) =ᶠ[𝓝 0]
      fun z => (d*a) * part Y f (change a s z) := by
  have ht : Tendsto (@Prod.fst ℝ ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto _
  have hg := change_smooth hs a
  filter_upwards [ht.eventually hs,hg,(hg.tend (change_zero hs0 a)).eventually hf] with z h h1 h2
  have he := (((h2.differentiableAt (by simp)).hasFDerivAt.comp z
    (h1.differentiableAt (by simp)).hasFDerivAt).const_mul d).fderiv
  have hy : fderiv ℝ (change a s) z Y = a • Y := by
    rw [change_apply (h.differentiableAt (by simp))]
    simp [Y]
  unfold part
  simp only [Function.comp_def] at he
  rw [he]
  simp [hy,mul_assoc]

theorem second_change (hf : Smooth f) (hc : fderiv ℝ f 0 = 0) (hs : Smooth s)
    (hs0 : s 0 = 0) (d a : ℝ) :
    let H := fun z => d * f (change a s z)
    let t := deriv s 0
    part X (part X H) 0 =
      d * (part X (part X f) 0 + 2*t*part X (part Y f) 0 + t^2*part Y (part Y f) 0) ∧
    part X (part Y H) 0 = d * a * (part X (part Y f) 0 + t*part Y (part Y f) 0) ∧
    part Y (part Y H) 0 = d * a^2 * part Y (part Y f) 0 := by
  intro H t
  have hg := change_smooth hs a
  have h0 := change_zero hs0 a
  have hx : fderiv ℝ (change a s) 0 X = X + t • Y := by
    rw [change_apply hs.diff]
    simp [X,Y,t]
  have hy : fderiv ℝ (change a s) 0 Y = a • Y := by
    rw [change_apply hs.diff]
    simp [Y]
  have hm := second_comp (f := f) ((hg.tend h0).eventually hf) hg (by rwa [h0]) d
  have hsym := commute hf.zero Y X
  simp only [part_part hf.zero] at hsym
  unfold H
  simp only [hm,hx,hy,h0,part_part hf.zero,map_add,map_smul,add_apply,
    smul_apply,smul_eq_mul,hsym]
  constructor
  · ring
  constructor <;> ring

theorem shear_third (hf : Smooth f) (h3 : part Y (part Y (part Y f)) 0 = 0) (t d a : ℝ) :
    let H := fun z => d * f (change a (fun x => t*x) z)
    part X (part Y (part Y H)) 0 = d*a^2 * part X (part Y (part Y f)) 0 ∧
    part X (part X (part Y H)) 0 =
      d*a * (part X (part X (part Y f)) 0 + 2*t * part X (part Y (part Y f)) 0) := by
  intro H
  let g := change a (fun x => t*x)
  have hs : Smooth (fun x : ℝ => t*x) := Eventually.of_forall fun _ => by fun_prop
  have hz : t*0 = 0 := mul_zero t
  have hg := change_smooth hs a
  have h0 : g 0 = 0 := change_zero hz a
  have he : part Y H =ᶠ[𝓝 0] fun z => d*a*part Y f (g z) := y_change hf hs hz d a
  have hx : ∀ z, fderiv ℝ g z X = X + t • Y := by
    intro z
    unfold g
    rw [change_apply (s := fun x => t*x) (by fun_prop)]
    simp [X,Y]
  have step {F : Plane → ℝ} (h : Smooth F) (b : ℝ) :
      part X (fun z => b*F (g z)) =ᶠ[𝓝 0]
        fun z => b*(part X F (g z) + t*part Y F (g z)) := by
    filter_upwards [hg,(hg.tend h0).eventually h] with z h1 h2
    have hr := (((h2.differentiableAt (by simp)).hasFDerivAt.comp z
      (h1.differentiableAt (by simp)).hasFDerivAt).const_mul b).fderiv
    unfold part
    simp only [Function.comp_def] at hr
    unfold g at hx ⊢
    rw [hr]
    simp [hx]
  have hev (u : Plane) : part u (part Y H) =ᶠ[𝓝 0]
      part u (fun z => d*a*part Y f (g z)) :=
    he.eventuallyEq_nhds.mono fun _ hh => DFunLike.congr_fun hh.fderiv_eq u
  have hyy := (hev Y).trans (y_change (hf.dp Y) hs hz (d*a) a)
  have hxy := (hev X).trans (step (hf.dp Y) (d*a))
  have hxx : Smooth (fun z => part X (part Y f) z + t*part Y (part Y f) z) := by
    filter_upwards [(hf.dp Y).dp X,(hf.dp Y).dp Y] with z h1 h2
    exact h1.add (contDiffAt_const.mul h2)
  constructor
  · have eq := DFunLike.congr_fun (hyy.fderiv_eq (𝕜 := ℝ)) X
    change part X (part Y (part Y H)) 0 = part X (fun z => d*a*a*part Y (part Y f) (g z)) 0 at eq
    rw [eq, (step ((hf.dp Y).dp Y) (d*a*a)).eq_of_nhds, h0,h3]
    ring
  · have eq := DFunLike.congr_fun (hxy.fderiv_eq (𝕜 := ℝ)) X
    change part X (part X (part Y H)) 0 = part X (fun z => d*a*(part X (part Y f) (g z) + t*part Y (part Y f) (g z))) 0 at eq
    rw [eq, (step hxx (d*a)).eq_of_nhds,h0]
    have heq (v : Plane) :
        part v (fun z => part X (part Y f) z + t*part Y (part Y f) z) 0 =
        part v (part X (part Y f)) 0 + t*part v (part Y (part Y f)) 0 := by
      have hd := (((hf.dp Y).dp X).diff.hasFDerivAt.add
        (((hf.dp Y).dp Y).diff.hasFDerivAt.const_mul t)).fderiv
      exact DFunLike.congr_fun hd v
    rw [heq, heq, commute (hf.dp Y).zero Y X,h3]
    ring

end
end QS.RankDisk.Gauge
