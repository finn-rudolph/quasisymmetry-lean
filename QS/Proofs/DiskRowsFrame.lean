module

public import QS.Lib.Vector3
public import QS.Proofs.DiskRowsLinear
public import QS.Proofs.DiskRowsMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.Ring

@[expose] public section

/-! The axial derivative commutes with the binary jet on the open disk.
We prove this by successively peeling off a transverse derivative. -/

namespace QS.DiskRows

open Pressure RankDisk Filter Topology
open scoped ContDiff

noncomputable section

variable {d : BoozerDisk} {F : Field} {P : Poly}

def diffAt (v : ℝ × ℝ × ℝ) (F : Field) (x : ℝ × ℝ × ℝ) := fderiv ℝ F x v

def el : ℝ × ℝ × ℝ := (1,0,0)

theorem diff_sm (h : ContDiffOn ℝ ∞ F d.domain) (v : ℝ × ℝ × ℝ) :
    ContDiffOn ℝ ∞ (diffAt v F) d.domain :=
  (h.fderiv_of_isOpen (DiskRadial.isOpen_domain d) (by simp)).clm_apply contDiffOn_const

theorem mixed (h : ContDiffOn ℝ ∞ F d.domain) (v w : ℝ × ℝ × ℝ)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ d.domain) :
    diffAt v (diffAt w F) x = diffAt w (diffAt v F) x := by
  have ho := DiskRadial.isOpen_domain d
  have hh := (((h.fderiv_of_isOpen ho (m := ∞) (by simp)).differentiableOn
    (by simp) x hx).differentiableAt (ho.mem_nhds hx)).hasFDerivAt
  have e : ∀ a b, diffAt a (diffAt b F) x = fderiv ℝ (fderiv ℝ F) x a b := by
    intro a b
    have hh' := hh.clm_apply (hasFDerivAt_const b x (𝕜 := ℝ))
    unfold diffAt
    rw [hh'.fderiv]
    simp
  rw [e,e]
  exact (h.contDiffAt (ho.mem_nhds hx)).isSymmSndFDerivAt
    (by simp [minSmoothness_of_isRCLikeNormedField]) v w

theorem diff_du (P : Poly) : du (D P) = D (du P) := by
  apply poly_ext; intro i j
  rw [cf_du,cf_D,cf_D,cf_du]
  funext l
  change _ = deriv (fun t => (((i:ℝ → ℝ)+1) l) * coeff P (i+1) j t) l
  rw [deriv_const_mul_field]; rfl

theorem diff_dv (P : Poly) : dv (D P) = D (dv P) := by
  apply poly_ext; intro i j
  rw [cf_dv,cf_D,cf_D,cf_dv]
  funext l
  change _ = deriv (fun t => (((j:ℝ → ℝ)+1) l) * coeff P i (j+1) t) l
  rw [deriv_const_mul_field]; rfl

theorem diff_center {n : ℕ} (h : Fit d n P F) (hf : ContDiffOn ℝ ∞ F d.domain) :
    coeff (jetPoly (diffAt el F) n - D P) 0 0 = 0 := by
  rw [cf_sub,cf_jetPoly_of_le _ (by omega),cf_D,h.cf (by omega),sub_eq_zero]
  simp only [jet_eval_zero]
  funext l
  have hx : (l,(0:ℝ × ℝ)) ∈ d.domain := ⟨trivial,h.sl.center l⟩
  have hd := ((hf.differentiableOn (by simp) _ hx).differentiableAt
    ((DiskRadial.isOpen_domain d).mem_nhds hx)).hasFDerivAt
  exact (hd.comp_hasDerivAt l ((hasDerivAt_id l).prodMk
    (hasDerivAt_const l (0:ℝ × ℝ)))).deriv.symm

theorem Fit.diff {n : ℕ} (h : Fit d n P F) (hf : ContDiffOn ℝ ∞ F d.domain) :
    Fit d n (D P) (diffAt el F) := by
  induction n generalizing P F with
  | zero =>
    refine ⟨h.sl,sliced (diff_sm hf el),highOrder_of_cf ?_⟩
    intro i j hij
    obtain rfl : i=0 := by omega
    obtain rfl : j=0 := by omega
    exact diff_center h hf
  | succ n ih =>
    have hu := ih (h.ux.congr (G := diffAt (0,1,0) F) fun _ hx => partial_eq hf hx (1,0)) (diff_sm hf (0,1,0))
    have hv := ih (h.vy.congr (G := diffAt (0,0,1) F) fun _ hx => partial_eq hf hx (0,1)) (diff_sm hf (0,0,1))
    have he : ∀ v, ∀ x ∈ d.domain, diffAt el (diffAt (0,v) F) x =
        partialAlong v (diffAt el F) x := fun v x hx => by
      rw [partial_eq (diff_sm hf el) hx, mixed hf el (0,v) hx]; rfl
    have hs := sliced (diff_sm hf el)
    refine ⟨h.sl,hs,highOrder_succ_of_d (diff_center h hf) ?_ ?_⟩
    · rw [du_sub,diff_du,jetPoly_du h.sl.isOpen h.sl.center hs]
      exact (hu.congr (he _)).jet
    · rw [dv_sub,diff_dv,jetPoly_dv h.sl.isOpen h.sl.center hs]
      exact (hv.congr (he _)).jet

end

end QS.DiskRows

/-! The sixth jet of the physical displacement and the three frame derivatives.
The last degree is auxiliary and will drop out of the curl. -/

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

abbrev VectorMap := ℝ × ℝ × ℝ → E3

def proj (e : ℝ → E3) (Z : VectorMap) (x : ℝ × ℝ × ℝ) := inner ℝ (Z x) (e x.1)

def actual (d : BoozerDisk) : Triple :=
  ⟨jetPoly (d.component (Frenet.normal d.axis)) 6,
   jetPoly (d.component (Frenet.binormal d.axis)) 6,
   jetPoly (d.component (deriv d.axis)) 6⟩

structure Fit3 (d : BoozerDisk) (n : ℕ) (A : Triple) (Z : VectorMap) : Prop where
  N : Fit d n A.N (proj (Frenet.normal d.axis) Z)
  L : Fit d n A.L (proj (Frenet.binormal d.axis) Z)
  T : Fit d n A.T (proj (deriv d.axis) Z)

theorem component_sm (hd : IsBoozerDisk U B p d) {e : ℝ → E3} (he : ContDiff ℝ ∞ e) :
    ContDiffOn ℝ ∞ (d.component e) d.domain :=
  (hd.smooth.sub (hd.smooth_axis.comp contDiff_fst).contDiffOn).inner ℝ
    (he.comp contDiff_fst).contDiffOn

theorem component_center (d : BoozerDisk) (e : ℝ → E3) :
    HighOrder 1 (jetPoly (d.component e) 6 - 0) := by
  apply const_order
  rw [cf_jetPoly_of_le _ (by decide), cf_zero]
  funext l
  rw [jet_eval_zero]
  change inner ℝ (d.X (l,0) - d.X (l,0)) (e l) = 0
  rw [sub_self,inner_zero_left]

theorem actual_center (d : BoozerDisk) : Close 1 origin (actual d) :=
  ⟨component_center _ _,component_center _ _,component_center _ _⟩

theorem disk_partial (hd : IsBoozerDisk U B p d) (e : ℝ → E3) {x : ℝ × ℝ × ℝ}
    (hx : x ∈ d.domain) (v : ℝ × ℝ) : partialAlong v (d.component e) x =
      inner ℝ (fderiv ℝ d.X x (0,v)) (e x.1) := by
  have h := ((hd.smooth.differentiableOn (by simp) x hx).differentiableAt
    ((DiskRadial.isOpen_domain d).mem_nhds hx)).hasFDerivAt
  have he : HasFDerivAt (fun z => d.X (x.1,z))
      ((fderiv ℝ d.X x).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) x.2 :=
    h.comp x.2 (hasFDerivAt_prodMk_right x.1 x.2)
  have hu := RankDisk.fderiv_component he.differentiableAt.hasFDerivAt (d.axis x.1) (e x.1) 1 v
  simp only [one_mul] at hu
  rw [he.fderiv] at hu
  exact hu

theorem actual_tilt (hd : IsBoozerDisk U B p d) (c : TransportPairs) :
    coeff (actual d).L 1 0 = (d.rowData c).k * (d.rowData c).σ := by
  let e := Frenet.binormal d.axis
  have h := Fit.jetPoly_fit hd (component_sm hd
    (binormal_contDiff hd.smooth_axis hd.curvature_pos)) 6
  have ht := h.ux.cf (by decide : 0+0 ≤ 5)
  rw [cf_du_10] at ht
  funext l
  have h1 := congrFun ht l
  rw [jet_eval_zero,disk_partial hd (Frenet.binormal d.axis) (x := (l,0,0)) ⟨trivial,center hd⟩] at h1
  change coeff (jetPoly (d.component e) 6) 1 0 l =
    Frenet.curvature d.axis l * (inner ℝ (d.Xu (l,0)) (e l) / Frenet.curvature d.axis l)
  rw [mul_div_cancel₀ _ (hd.curvature_pos l).ne']
  exact h1

theorem fit_Xu (hd : IsBoozerDisk U B p d) : Fit3 d 5 (Xu (actual d)) d.Xu := by
  have h : ∀ e : ℝ → E3, ContDiff ℝ ∞ e →
      Fit d 5 (du (jetPoly (d.component e) 6)) (proj e d.Xu) := by
    intro e he
    exact (Fit.jetPoly_fit hd (component_sm hd he) 6).ux.congr
      fun _ hx => disk_partial hd e hx _
  exact ⟨h _ (normal_contDiff hd.smooth_axis hd.curvature_pos),
    h _ (binormal_contDiff hd.smooth_axis hd.curvature_pos),h _ (hd.smooth_axis.iterate_deriv 1)⟩

theorem fit_Xv (hd : IsBoozerDisk U B p d) : Fit3 d 5 (Xv (actual d)) d.Xv := by
  have h : ∀ e : ℝ → E3, ContDiff ℝ ∞ e →
      Fit d 5 (dv (jetPoly (d.component e) 6)) (proj e d.Xv) := by
    intro e he
    exact (Fit.jetPoly_fit hd (component_sm hd he) 6).vy.congr
      fun _ hx => disk_partial hd e hx _
  exact ⟨h _ (normal_contDiff hd.smooth_axis hd.curvature_pos),
    h _ (binormal_contDiff hd.smooth_axis hd.curvature_pos),h _ (hd.smooth_axis.iterate_deriv 1)⟩

theorem diff_component (hd : IsBoozerDisk U B p d) {e : ℝ → E3} (he : ContDiff ℝ ∞ e)
    {x : ℝ × ℝ × ℝ} (hx : x ∈ d.domain) {v : E3} (hv : HasDerivAt e v x.1) :
    diffAt el (d.component e) x = inner ℝ (d.X x - d.axis x.1) v +
      inner ℝ (d.Xl x - deriv d.axis x.1) (e x.1) := by
  have h : HasDerivAt (fun t : ℝ => (t,x.2)) el x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const _ _)
  have hh := ((component_sm hd he).differentiableOn (by simp) x hx).differentiableAt
    ((DiskRadial.isOpen_domain d).mem_nhds hx)
  have hX := (hd.smooth.differentiableOn (by simp) x hx).differentiableAt
    ((DiskRadial.isOpen_domain d).mem_nhds hx)
  have hγ := (hd.smooth_axis.differentiable (by simp) x.1).hasDerivAt
  exact (hh.hasFDerivAt.comp_hasDerivAt_of_eq x.1 h rfl).unique
    (((hX.hasFDerivAt.comp_hasDerivAt_of_eq x.1 h rfl).sub hγ).inner ℝ hv)

theorem fit_Xl (hd : IsBoozerDisk U B p d) (c : TransportPairs) :
    Fit3 d 5 (Xl (d.rowData c) (actual d)) d.Xl := by
  have hn := normal_contDiff hd.smooth_axis hd.curvature_pos
  have hb := binormal_contDiff hd.smooth_axis hd.curvature_pos
  have ht : ContDiff ℝ ∞ (deriv d.axis) := hd.smooth_axis.iterate_deriv 1
  have N := Fit.jetPoly_fit hd (component_sm hd hn) 6
  have L := Fit.jetPoly_fit hd (component_sm hd hb) 6
  have T := Fit.jetPoly_fit hd (component_sm hd ht) 6
  let k := Frenet.curvature d.axis
  let τ := Frenet.torsion d.axis
  constructor
  · have h := (((N.diff (component_sm hd hn)).add (T.ax_mul k)).sub (L.ax_mul τ)).of_le
      (by decide : 5 ≤ 6)
    refine h.congr ?_
    intro x hx
    rw [diff_component hd hn hx
      (Frame.hasDerivAt_normal hd.smooth_axis hd.unit_speed hd.curvature_pos x.1)]
    simp only [proj,BoozerDisk.component,inner_add_right,inner_sub_left,inner_smul_right,
      Frame.inner_tangent_normal hd.smooth_axis hd.unit_speed hd.curvature_pos,k,τ]
    ring
  · have h := ((L.diff (component_sm hd hb)).add (N.ax_mul τ)).of_le (by decide : 5 ≤ 6)
    refine h.congr ?_
    intro x hx
    rw [diff_component hd hb hx
      (Frame.hasDerivAt_binormal hd.smooth_axis hd.unit_speed hd.curvature_pos x.1)]
    simp only [proj,BoozerDisk.component,inner_sub_left,inner_smul_right,
      Frame.inner_tangent_binormal,τ]
    ring
  · have h := (((Fit.one hd 6).add (T.diff (component_sm hd ht))).sub (N.ax_mul k)).of_le
      (by decide : 5 ≤ 6)
    refine h.congr ?_
    intro x hx
    rw [diff_component hd ht hx (Frame.hasDerivAt_tangent hd.smooth_axis hd.curvature_pos x.1)]
    simp only [proj,BoozerDisk.component,inner_sub_left,inner_smul_right,
      real_inner_self_eq_norm_sq,hd.unit_speed,k]; ring

end

end QS.DiskRows
