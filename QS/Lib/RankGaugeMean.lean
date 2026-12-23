module

public import QS.Lib.RankGaugePivot
import QS.Lib.RankGaugeRadial
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The pullback minus the transported covector is independent of action time.
Use it, including at the core, to integrate the radial gauge on the section. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology PrimitiveRank
open scoped ContDiff

noncomputable section

variable {i : Input} {R : Product i}

namespace Input

def potential (i : Input) := defectPotential i.B i.Φ

theorem potential_smooth (i : Input) {x : E3} (hx : x ∈ i.U) :
    ContDiffAt ℝ ∞ i.potential x :=
  i.ang.potential_smooth.contDiffAt (i.eqm.isOpen.mem_nhds hx)

/-- The Lie derivative along the action is exactly canceled by differentiating
the potential. No invariance of the original magnetic covector is assumed. -/
theorem carried {x : E3} (h : x ∈ i.U) (w : E3) (t : ℝ) :
    inner ℝ (i.B (i.Φ t x)) (fderiv ℝ (i.Φ t) x w) - i.potential (i.Φ t x)*fderiv ℝ i.Ψ x w =
    inner ℝ (i.B x) w - i.potential x*fderiv ℝ i.Ψ x w := by
  let F := fun v => inner ℝ (i.B (i.Φ v x)) (fderiv ℝ (i.Φ v) x w) -
    i.potential (i.Φ v x) * fderiv ℝ i.Ψ x w
  have hd (v : ℝ) : HasDerivAt F 0 v := by
    have hv := i.act.mem h v
    have hp := i.act.hasDerivAt_pullback_form i.eqm.isOpen i.eqm.field_smooth h w v
    have hr := i.act.hasDerivAt_comp h
      ((i.potential_smooth hv).differentiableAt (by simp))
    have he := i.act.fderiv_invariant i.eqm.isOpen (f := i.Ψ) (v := v)
      (fun y hy => primitive_invariant i.fill i.core hy v) h
      (primitive_differentiableAt i.fill i.core hv) w
    rw [i.ang.lie_eq _ hv,he] at hp
    unfold potential at hr
    rw [i.ang.potential_deriv _ hv] at hr
    have hh := hp.sub (hr.mul_const (fderiv ℝ i.Ψ x w))
    rw [sub_self] at hh
    exact hh
  have he := is_const_of_deriv_eq_zero (fun v => (hd v).differentiableAt)
    (fun v => (hd v).deriv) t 0
  simpa only [F,i.act.zero x h,i.act.fderiv_zero i.eqm.isOpen h w] using he

end Input

namespace Plan

variable (D : Plan R)

def g : ℝ := D.d * i.A₀ / i.b

theorem gp : 0 < D.g := div_pos (mul_pos D.pos i.ap) i.bp

def units : DiskScale := ⟨i.b,D.d⟩

def H (z : Plane) := D.d * R.height (D.T z)

def sectionMap : Plane → E3 := R.sec ∘ D.T

def pair (z : Plane) := angularPairing i.B i.K (D.sectionMap z)

/-- Mean covector evaluated on a section displacement. Its value is known from
one phase by `Input.carried` and the zero mean of the potential. -/
def β (v z : Plane) :=
  inner ℝ (i.B (D.sectionMap z)) (fderiv ℝ D.sectionMap z v) -
  i.potential (D.sectionMap z) * fderiv ℝ i.Ψ (D.sectionMap z) (fderiv ℝ D.sectionMap z v)

theorem to_disk : ∀ᶠ z in 𝓝 0, D.T z ∈ orbitDisk := (D.smooth.tend D.zero).eventually near

theorem sH : Smooth D.H :=
  Filter.Eventually.mono (R.height_smooth.comp D.smooth D.zero) fun _ h =>
    contDiffAt_const.mul h

theorem H0 : D.H 0 = 0 := by simp [H,D.zero,R.height_zero]

theorem section_zero : D.sectionMap 0 = R.x := by simp [sectionMap,D.zero,R.base]

theorem ss : Smooth D.sectionMap := R.sec_smooth.comp D.smooth D.zero

theorem section_mem {z : Plane} (h : D.T z ∈ orbitDisk) : D.sectionMap z ∈ i.U := R.mem h 0

theorem pair0 : D.pair 0 = i.A₀ := by rw [pair,D.section_zero,i.core.pairing _ R.core]

theorem sp : Smooth D.pair := by
  filter_upwards [D.ss,D.to_disk] with z hz h
  have ht := i.eqm.isOpen.mem_nhds (D.section_mem h)
  exact ((i.eqm.field_smooth.contDiffAt ht).comp z hz).inner ℝ
    ((i.act.generator_smooth.contDiffAt ht).comp z hz)

theorem sb (v : Plane) : Smooth (D.β v) := by
  filter_upwards [D.ss,D.ss.der,D.to_disk] with z hz hd h
  have ht := i.eqm.isOpen.mem_nhds (D.section_mem h)
  have hw := hd.clm_apply (contDiffAt_const (c := v))
  have hf := (i.eqm.field_smooth.contDiffAt ht).comp z hz
  have hp := (i.potential_smooth (D.section_mem h)).comp z hz
  have hΨ := ((i.core.extended.primitive.smooth.contDiffAt ht).fderiv_right
    (m := ∞) (by simp)).comp z hz
  exact (hf.inner ℝ hw).sub (hp.mul (hΨ.clm_apply hw))

theorem moved {z : Plane} (h : D.T z ∈ orbitDisk) (hd : DifferentiableAt ℝ D.T z)
    (t : ℝ) (v : Plane) :
    fderiv ℝ R.W (t,D.T z) (0,fderiv ℝ D.T z v) =
      fderiv ℝ (i.Φ t) (D.sectionMap z) (fderiv ℝ D.sectionMap z v) := by
  have he : HasFDerivAt R.sec
      ((fderiv ℝ R.W (0,D.T z)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) (D.T z) :=
    ((R.ws h 0).differentiableAt (by simp)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_right _ _)
  rw [product_fderiv_shift R.prod i.act i.eqm.isOpen h, ContinuousLinearMap.comp_apply]
  unfold sectionMap
  rw [fderiv_comp z he.differentiableAt hd, he.fderiv]
  rfl

theorem pairing_disk {z : Plane} (h : D.T z ∈ orbitDisk) (hd : DifferentiableAt ℝ D.T z)
    (t : ℝ) (v : Plane) :
    inner ℝ (i.B (R.W (t,D.T z))) (fderiv ℝ R.W (t,D.T z) (0,fderiv ℝ D.T z v)) =
      D.β v z + i.potential (R.W (t,D.T z)) *
        fderiv ℝ i.Ψ (D.sectionMap z) (fderiv ℝ D.sectionMap z v) := by
  rw [D.moved h hd, product_shift R.prod h, ← sub_eq_iff_eq_add]
  exact Input.carried (D.section_mem h) _ t

theorem pairing_time {z : Plane} (h : D.T z ∈ orbitDisk) (t : ℝ) :
    angularPairing i.B i.K (R.W (t,D.T z)) = D.pair z := by
  unfold pair sectionMap
  rw [(R.profiles (t,D.T z) h).2.1,Function.comp_apply,Product.sec,
    (R.profiles (0,D.T z) h).2.1,R.signed_eq h t,R.signed_eq h 0]

theorem signed {z : Plane} (h : D.T z ∈ orbitDisk) (t : ℝ) :
    i.signed (R.W (t,D.T z)) = (i.A₀ / D.d) * D.H z := by
  rw [R.signed_eq h,H,← mul_assoc,div_mul_cancel₀ _ D.pos.ne']

theorem primitive_deriv {z : Plane} (h : D.T z ∈ orbitDisk) (hd : ContDiffAt ℝ ∞ D.T z)
    (v : Plane) :
    fderiv ℝ i.Ψ (D.sectionMap z) (fderiv ℝ D.sectionMap z v) =
      i.ε * (i.A₀ / D.d) * part v D.H z := by
  have hs : DifferentiableAt ℝ D.sectionMap z :=
    (((R.ws h 0).comp (D.T z) (contDiffAt_const.prodMk contDiffAt_id)).comp z hd).differentiableAt
      (by simp)
  have hp := primitive_differentiableAt i.fill i.core (D.section_mem h)
  have he : HasFDerivAt D.H _ z :=
    (divide_const (((hp.hasFDerivAt.comp z hs.hasFDerivAt).sub_const i.Ψ₀).const_mul i.ε)
      i.A₀).const_mul D.d
  rw [part,he.fderiv]
  simp only [smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
  have h1 := i.ap.ne'
  have h2 := D.pos.ne'
  field_simp
  nlinarith [congrArg (fun t => t *
    fderiv ℝ i.Ψ (D.sectionMap z) (fderiv ℝ D.sectionMap z v)) i.e2]

end Plan

structure Shift (D : Plan R) where
  f : Plane → ℝ
  b : Plane → ℝ
  sf : Smooth f
  sb : Smooth b
  radial : ∀ᶠ z in 𝓝 0,
    D.β X z - D.pair z * part X f z = -z.2 * b z ∧
    D.β Y z - D.pair z * part Y f z = z.1 * b z

theorem shift_exists (D : Plan R) : Nonempty (Shift D) := by
  obtain ⟨f,b,hf,hb,h⟩ := radial_gauge (D.sb X) (D.sb Y) D.sp (D.pair0.symm ▸ i.ap.ne')
  exact ⟨⟨f,b,hf,hb,h⟩⟩

end
end QS.RankDisk.Gauge
