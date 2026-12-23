module

public import QS.Proofs.InnerJacobian
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import QS.Lib.SmoothFlowCompact
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Compactness.LocallyCompact

/-! # Moving in the two Fourier coordinates (step C5.4)

Where `j ≠ 0` the field `(∇v × B)/((∇u × ∇v) · B)` increases `u` at unit
speed and keeps `v` fixed, and the same with `u` and `v` interchanged. On
the compact line `G` both flows exist for a uniform time. Moving first in
`u` by `Re ζ` and then in `v` by `Im ζ` gives a map `F(ζ, x)` with
`u + iv = ζ` at `F(ζ, x)`. Undoing the two flows in reverse order recovers
`x`, analytically.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology SmoothFlow JointBoozer
open scoped ContDiff

variable {V U K G Γ : Set E3} {u v b s : E3 → ℝ} {B : E3 → E3} {I : Set ℝ}

/-- A local flow near the compact set `K` that increases `u` at unit speed
and fixes `v`, for times `|t| < ε`, and can be undone. -/
structure Shift (K V : Set E3) (u v : E3 → ℝ) (φ : ℝ × E3 → E3) (ε : ℝ) : Prop where
  zero : ∀ x ∈ K, φ (0,x) = x
  step : ∀ x ∈ K, ∀ t : ℝ, |t| < ε →
    AnalyticAt ℝ φ (t,x) ∧ φ (t,x) ∈ V ∧ u (φ (t,x)) = u x + t ∧ v (φ (t,x)) = v x ∧
    AnalyticAt ℝ φ (-t,φ (t,x)) ∧ φ (-t,φ (t,x)) = x

private theorem shift (ho : IsOpen V) (hk : IsCompact K) (hs : K ⊆ V)
    (hu : AnalyticOnNhd ℝ u V) (hv : AnalyticOnNhd ℝ v V) (hb : AnalyticOnNhd ℝ B V)
    (hn : ∀ x ∈ V, jac B u v x ≠ 0) : ∃ ε > 0, ∃ φ, Shift K V u v φ ε := by
  let A x := cross (gradient v x) (B x)
  let J x := inner ℝ (gradient u x) (A x)
  let Z x := (J x)⁻¹ • A x
  have ne (x) (hx : x ∈ V) : J x ≠ 0 := by
    unfold J A
    rw [← inner_cross_eq]
    exact (div_ne_zero_iff.mp (hn x hx)).1
  have ha : AnalyticOnNhd ℝ Z V := by
    intro x hx
    have hc := contDiffAt_cross (n := ω) (contDiffAt_gradient (hv _ hx).contDiffAt)
      (hb _ hx).contDiffAt
    have hj : ContDiffAt ℝ ω J x := (contDiffAt_gradient (hu _ hx).contDiffAt).inner ℝ hc
    exact ((hj.inv (ne x hx)).smul hc).analyticAt
  have du (x) (hx : x ∈ V) : fderiv ℝ u x (Z x) = 1 := by
    rw [fderiv_eq_inner_gradient, show Z x = _ from rfl, inner_smul_right]
    exact inv_mul_cancel₀ (ne x hx)
  have dv (x) (_ : x ∈ V) : fderiv ℝ v x (Z x) = 0 := by
    unfold Z A
    rw [fderiv_eq_inner_gradient, inner_smul_right, real_inner_comm, inner_cross_self_left, mul_zero]
  have h1 (x) (hx : x ∈ V) : ContDiffAt ℝ 1 Z x := (ha x hx).contDiffAt
  obtain ⟨ε,hε,N,hN,hsub,φ,hφ⟩ := exists_isFlow_of_compact ho h1 hk hs
  have h0 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr hε,hε⟩
  have an := hφ.analyticOnNhd ho ha hN h0
  obtain ⟨δ,hδ,hle,he⟩ := exists_tube hε hN hk hsub hφ an.continuousOn
  refine ⟨δ,hδ,φ,fun x hx => (hφ _ (hsub hx)).1,fun x hx t ht => ?_⟩
  have ht' : t ∈ Ioo (-ε) ε := abs_lt.mp (ht.trans hle)
  have ht'' : -t ∈ Ioo (-ε) ε := abs_lt.mp (by rw [abs_neg]; exact ht.trans hle)
  have hxm := hsub hx
  have htm := he t (Ioo_subset_Icc_self (abs_lt.mp ht)) x hx
  refine ⟨an _ ⟨ht',hxm⟩, ((hφ x hxm).2 _ ht').1, ?_, ?_, an _ ⟨ht'',htm⟩, ?_⟩
  · simpa only [one_mul] using hφ.first_integral h0
      (fun z hz => (hu z hz).differentiableAt.hasFDerivAt) du hxm ht'
  · simpa only [zero_mul, add_zero] using hφ.first_integral h0
      (fun z hz => (hv z hz).differentiableAt.hasFDerivAt) dv hxm ht'
  · rw [← hφ.add_time h1 h0 hxm ht' htm ht'' (by rwa [neg_add_cancel]), neg_add_cancel,
      (hφ _ hxm).1]

/-- Step C5.4. There are `ε > 0` and maps `F`, `R` such that for `x` on the
line `G` and `|ζ| < ε` the point `F(ζ, x)` has `u + iv = ζ`, and
`R(F(ζ, x)) = x`. All of this is analytic. -/
theorem lifts (q : Pair U Γ B s I u v b) (ho : IsOpen U) (hb : AnalyticOnNhd ℝ B U)
    (hk : IsCompact G) (hg : G ⊆ U)
    (h : ∀ x ∈ G, u x = 0 ∧ v x = 0 ∧ jac B u v x ≠ 0)
    (hj : AnalyticOnNhd ℝ (jac B u v) U) :
    ∃ ε > 0, ∃ (F : ℂ × E3 → E3) (R : E3 → E3), (∀ x ∈ G, F (0,x) = x) ∧
      ∀ x ∈ G, ∀ z : ℂ, ‖z‖ < ε → AnalyticAt ℝ F (z,x) ∧ F (z,x) ∈ U ∧
        u (F (z,x)) = z.re ∧ v (F (z,x)) = z.im ∧ AnalyticAt ℝ R (F (z,x)) ∧ R (F (z,x)) = x := by
  let V := {x ∈ U | jac B u v x ≠ 0}
  have op : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (ho.mem_nhds hx.1) ((hj _ hx.1).continuousAt.eventually_ne hx.2)
  have sub : V ⊆ U := fun _ h => h.1
  have gs : G ⊆ V := fun x hx => ⟨hg hx,(h x hx).2.2⟩
  obtain ⟨K,hK,hi,hs⟩ := exists_compact_between hk op gs
  have ih := interior_subset.trans hs
  obtain ⟨r,hr,φ,hφ⟩ := shift isOpen_interior hk hi (q.left.mono (ih.trans sub))
    (q.right.mono (ih.trans sub)) (hb.mono (ih.trans sub)) (fun _ hx => (ih hx).2)
  have hne (x) (hx : x ∈ V) : jac B v u x ≠ 0 := by
    have he : jac B v u x = -jac B u v x := by
      unfold jac
      rw [cross_swap, inner_neg_left, neg_div]
    rw [he]; exact neg_ne_zero.mpr hx.2
  obtain ⟨t,ht,ψ,hψ⟩ := shift op hK hs (q.right.mono sub) (q.left.mono sub) (hb.mono sub) hne
  let F := fun p : ℂ × E3 => ψ (p.1.im, φ (p.1.re,p.2))
  let R := fun x => φ (-u x, ψ (-v x,x))
  refine ⟨min r t,lt_min hr ht,F,R,fun x hx => ?_,fun x hx z hz => ?_⟩
  · unfold F
    simp only [Complex.zero_re, Complex.zero_im, hφ.zero x hx, hψ.zero x (interior_subset (hi hx))]
  obtain ⟨af,hf,uf,vf,af',ef⟩ := hφ.step x hx z.re
    ((Complex.abs_re_le_norm z).trans_lt (lt_min_iff.mp hz).1)
  obtain ⟨ag,hg,vg,ug,ag',eg⟩ := hψ.step _ (interior_subset hf) z.im
    ((Complex.abs_im_le_norm z).trans_lt (lt_min_iff.mp hz).2)
  rw [uf, (h x hx).1,zero_add] at ug
  rw [vf,(h x hx).2.1,zero_add] at vg
  have eg' : ψ (-v (F (z,x)),F (z,x)) = φ (z.re,x) := by
    rw [show v (F (z,x)) = z.im from vg]
    exact eg
  have eu : u (F (z,x)) = z.re := ug
  refine ⟨?_, sub hg, ug, vg, ?_, ?_⟩
  · have ar : AnalyticAt ℝ (fun p : ℂ × E3 => p.1.re) (z,x) :=
      (Complex.reCLM.analyticAt _).comp analyticAt_fst
    have ai : AnalyticAt ℝ (fun p : ℂ × E3 => p.1.im) (z,x) :=
      (Complex.imCLM.analyticAt _).comp analyticAt_fst
    exact ag.comp (f := fun p : ℂ × E3 => (p.1.im,φ (p.1.re,p.2)))
      (ai.prod (af.comp (f := fun p : ℂ × E3 => (p.1.re,p.2)) (ar.prod analyticAt_snd)))
  · have H : AnalyticAt ℝ ψ (-v (F (z,x)),F (z,x)) := by
      rw [show v (F (z,x)) = z.im from vg]; exact ag'
    have A : AnalyticAt ℝ φ (-u (F (z,x)),ψ (-v (F (z,x)),F (z,x))) := by
      rw [eu,eg']; exact af'
    exact A.comp (f := fun y => (-u y,ψ (-v y,y))) ((q.left _ (sub hg)).neg.prod
      (H.comp (f := fun y => (-v y,y)) ((q.right _ (sub hg)).neg.prod analyticAt_id)))
  · unfold R
    rw [eu,eg']
    exact ef

end QS.Inner
