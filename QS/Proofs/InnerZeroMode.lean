module

public import QS.Proofs.InnerBox
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # A line on which a Fourier coefficient vanishes regularly (steps C4.4 (i) and C5.3)

Let `c = u + iv` be a Fourier coefficient that vanishes on the innermost
set `G`, with `∇u ≠ 0` at a point `x` of a line `L` in `G`. In a flow box
at `x` the set `G` lies on the surface `u = 0`, and the arc `k` is the
curve `u = 0` in a surface transverse to the field. This gives a slice. If
moreover `x` is the only point of the arc in `G`, then the Jacobian
`j = (∇u × ∇v) · B/|B|²` is not zero at `x` (step C5.3), and hence on `G`,
where `j` is constant. This is recorded as `Coordinates`.
-/

@[expose] public section

namespace QS.Inner

open Set Filter Topology SmoothFlow Analytic

variable {U Γ G L : Set E3} {B : E3 → E3} {p s m u v b T : E3 → ℝ} {D : ℕ → Set E3}
    {I : Set ℝ} {c : ℤ → E3 → ℂ} {φ : ℝ × E3 → E3} {x a n : E3}

private theorem disk (ha : AnalyticAt ℝ u x) (h0 : u x = 0)
    (h1 : fderiv ℝ u x a = 1) (h2 : fderiv ℝ u x n = 0) :
    ∃ P : ℝ × ℝ → E3, AnalyticAt ℝ P 0 ∧ P 0 = x ∧
      HasDerivAt (fun q => P (q,0)) a 0 ∧ HasDerivAt (fun r => P (0,r)) n 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℝ × ℝ), u (P z) = z.1 := by
  let R := fun z : ℝ × ℝ => x + z.1 • a + z.2 • n
  let H := fun z : ℝ × ℝ => (u (R z), z.2)
  have he : R 0 = x := by simp [R]
  have hz : H 0 = 0 := Prod.ext (he ▸ h0 : u (R 0) = 0) rfl
  have hr : AnalyticAt ℝ R 0 := (analyticAt_const.add
    (analyticAt_fst.smul analyticAt_const)).add (analyticAt_snd.smul analyticAt_const)
  have hu : AnalyticAt ℝ u (R 0) := by rwa [he]
  have hh : AnalyticAt ℝ H 0 := (hu.comp hr).prod analyticAt_snd
  let A := ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)
  have dr := ((hasFDerivAt_const (𝕜 := ℝ) x (0 : ℝ × ℝ)).add
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const a)).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).smul_const n)
  have hr' (z : ℝ × ℝ) : fderiv ℝ R 0 z = z.1 • a + z.2 • n := by
    unfold R
    erw [dr.fderiv]
    simp
  have dh : HasFDerivAt H (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    have d := (hu.differentiableAt.hasFDerivAt.comp 0 hr.differentiableAt.hasFDerivAt).prodMk
      (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ)))
    convert d using 1
    · rfl
    refine ContinuousLinearMap.ext fun z => Prod.ext ?_ rfl
    simp [A, he, hr', map_smul, h1, h2]
  have hs : HasStrictFDerivAt H (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 :=
    (hh.contDiffAt (n := 1)).hasStrictFDerivAt dh one_ne_zero
  let e := hs.toOpenPartialHomeomorph H
  have hε : 0 ∈ e.source := hs.mem_toOpenPartialHomeomorph_source
  have e0 : e 0 = 0 := hz
  have e' : e.symm 0 = 0 := by simpa only [e0] using e.left_inv hε
  have ai : AnalyticAt ℝ e.symm 0 := by
    simpa only [e0] using e.analyticAt_symm' (i := A) hε hh dh.fderiv
  have di : HasFDerivAt e.symm (A : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) 0 := by
    have di' := hs.to_localInverse.hasFDerivAt
    rw [hz] at di'
    exact di'
  have har : AnalyticAt ℝ R (e.symm 0) := by rwa [e']
  have dp := har.differentiableAt.hasFDerivAt.comp 0 di
  rw [e'] at dp
  refine ⟨R ∘ e.symm, har.comp ai, by rw [Function.comp_apply, e', he], ?_, ?_, ?_⟩
  · have d := dp.comp_hasDerivAt (f := fun q : ℝ => (q,(0:ℝ))) 0 ((hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const _ (0 : ℝ)))
    simpa [A, hr', Function.comp_def] using d
  · have d := dp.comp_hasDerivAt (f := fun q : ℝ => ((0:ℝ),q)) 0 ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hasDerivAt_id' _))
    simpa [A, hr', Function.comp_def] using d
  · have hh0 : 0 ∈ e.target := by simpa only [e0] using e.map_source hε
    filter_upwards [e.open_target.mem_nhds hh0] with z hz'
    exact congrArg Prod.fst (e.right_inv hz')

/-- What the inner filling needs: a pair `u, v` of Fourier coordinates that
vanish on `G`, with Jacobian `(∇u × ∇v) · B/|B|² ≠ 0` on `G`. -/
def Coordinates (U Γ : Set E3) (B : E3 → E3) (s : E3 → ℝ) (I : Set ℝ) (G : Set E3) : Prop :=
  ∃ u v b, Pair U Γ B s I u v b ∧
    ∀ x ∈ G, u x = 0 ∧ v x = 0 ∧ jac B u v x ≠ 0

/-- Step C4.4, case (i). If `u` and `v` vanish on `G` and `∇u ≠ 0` at `x`,
there is a slice at `x`, with the arc `u = 0`. Where the arc meets `G` only
at `x`, the pair `u, v` has nonzero Jacobian on `G`. -/
theorem zero_slice (d : ClosedData U Γ B p s I T c) (hm : Inv U Γ s I m)
    (g : Core U m G D) (h : AnalyticFlow B U φ) (hl : IsMagneticAxis U L B)
    (hx : x ∈ G) (hxl : x ∈ L) (q : Pair U Γ B s I u v b)
    (hz : ∀ y ∈ G, u y = 0 ∧ v y = 0) (hn : gradient u x ≠ 0) :
    Slice G L x (Coordinates U Γ B s I G) := by
  have hxU := g.sub hx
  have hB := d.eq.nonzero x hxU
  have hperp : inner ℝ (gradient u x) (B x) = 0 := by
    rw [← fderiv_eq_inner_gradient, (q.turn x hxU).1, (hz _ hx).2, mul_zero, neg_zero]
  let a := (‖gradient u x‖ ^ 2)⁻¹ • gradient u x
  let n := cross (gradient u x) (B x)
  have hne := pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)
  have ha : fderiv ℝ u x a = 1 := by
    rw [fderiv_eq_inner_gradient, show a = _ from rfl, inner_smul_right,
      real_inner_self_eq_norm_sq, inv_mul_cancel₀ hne]
  have hn' : fderiv ℝ u x n = 0 := by
    rw [fderiv_eq_inner_gradient, real_inner_comm]; exact inner_cross_self_left _ _
  obtain ⟨P, hp, ep, da, dn, e⟩ := disk (q.left x hxU) (hz _ hx).1 ha hn'
  have hab : inner ℝ a n = 0 := by
    unfold a
    rw [real_inner_smul_left, real_inner_comm, inner_cross_self_left, mul_zero]
  obtain ⟨E, hE, h0, hE'⟩ := box h hxU hB hp ep da dn (smul_ne_zero (inv_ne_zero hne) hn)
    (perp_ne hn hB hperp) hab (by unfold a; rw [real_inner_smul_left, hperp, mul_zero])
    (inner_cross_self_right _ _)
  let k := fun r : ℝ => P (0,r)
  let l := fun r : ℝ => P (r,0)
  have hk : AnalyticAt ℝ k 0 :=
    hp.comp (f := fun r : ℝ => ((0 : ℝ),r)) (analyticAt_const.prod analyticAt_id)
  have hal : AnalyticAt ℝ l 0 :=
    hp.comp (f := fun r : ℝ => (r,(0 : ℝ))) (analyticAt_id.prod analyticAt_const)
  refine ⟨E, k, hE, h0, hk, ep, ?_, ?_, ?_⟩
  · have hc : ContinuousAt (fun z : Space => (z.1,z.2.1)) 0 :=
      continuousAt_fst.prodMk_nhds (continuousAt_fst.comp continuousAt_snd)
    filter_upwards [g.box_mem h hm.1 (d.tangent _ hm) hp (by rwa [ep]) hE', hc.eventually e]
      with z hmem he
    rw [hmem]
    change u (P (z.1,z.2.1)) = z.1 at he
    constructor
    · intro hg
      have hq := he.symm.trans (hz _ hg).1
      rw [hq] at hg
      exact ⟨hq,hg⟩
    · rintro ⟨hq,hk'⟩
      rw [hq]
      exact hk'
  · refine .of_forall fun t => ?_
    have hep : P (0,0) = x := ep
    rw [hE', hep, ← orbit h hl hxl]
    exact mem_range_self t
  · have hk0 : k 0 = x := ep
    rcases g.arc hk (hk0.symm ▸ hx) (hk0.symm ▸ hm.1 x hxU) with he | he
    · exact .inr he
    have hu : ∀ᶠ r in 𝓝 0, u (k r) = 0 :=
      ((continuousAt_const (y := (0 : ℝ))).prodMk_nhds (continuousAt_id (x := (0 : ℝ)))).eventually e
    have ht : ∀ᶠ r in 𝓝 0, u (l r) = r :=
      ((continuousAt_id (x := (0 : ℝ))).prodMk_nhds (continuousAt_const (y := (0 : ℝ)))).eventually e
    have hj := q.rank d hm g hx hn (hz _ hx).2 (fun z hz' => (hz z hz').1) hk hal hk0 ep hu ht he
    refine .inl ⟨u,v,b,q, fun y hy => ⟨(hz y hy).1, (hz y hy).2, ?_⟩⟩
    rwa [core_const d hm g (q.jac_inv d) hy hx]

end QS.Inner
