module

public import QS.Lib.RankGaugePlane
public import QS.Defs.PhysicalRankOneRows
public import QS.Defs.RankEstimates
public import QS.Defs.SingularOrbit
import QS.Proofs.CoreActionSlice
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.AngularDefect
import QS.Proofs.SingularDefectBounds
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A section of the given circle action inside the signed-label neighborhood.
We retain both the angular potential and the estimates for this same action. -/

@[expose] public section

namespace QS.RankDisk.Gauge

open Filter Topology Set PrimitiveRank
open scoped ContDiff

noncomputable section

structure Input where
  U : Set E3
  Γ : Set E3
  B : E3 → E3
  p : E3 → ℝ
  s : E3 → ℝ
  I : Set ℝ
  Φ : ℝ → E3 → E3
  K : E3 → E3
  Ψ : E3 → ℝ
  A : ℝ → ℝ
  a : ℝ → ℝ
  F₀ : ℝ
  A₀ : ℝ
  Ψ₀ : ℝ
  ε : ℝ
  fill : IsAngularFilling U Γ B p s I
  core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀
  sig : HasPrimitiveSignature Γ K Ψ 1 ε

namespace Input

variable (i : Input)

def b : ℝ := Real.sqrt i.F₀

theorem bp : 0 < i.b := Real.sqrt_pos.2 i.core.axial.positive

theorem b2 : i.b^2 = i.F₀ := Real.sq_sqrt i.core.axial.positive.le

theorem ep : i.ε ≠ 0 := by rcases i.sig.sign with h|h <;> rw [h] <;> norm_num

theorem e2 : i.ε * i.ε = 1 := by rcases i.sig.sign with h|h <;> rw [h] <;> norm_num

theorem ap : 0 < i.A₀ := i.core.pairing_pos

theorem eqm : IsEquilibrium i.U i.B i.p := i.fill.equilibrium

theorem act : IsFreeCircleAction i.U i.Φ i.K := i.core.extended.action

theorem ang : HasAngularIdentities i.U i.B i.p i.Φ i.K i.Ψ :=
  (AngularDefect.proof.2 _ _ _ _ _ _ i.fill _ _ _ _ _ i.core.extended).1

def signed (x : E3) : ℝ := i.ε * (i.Ψ x - i.Ψ₀)

theorem signed_smooth : ContDiffOn ℝ ∞ i.signed i.U :=
  contDiffOn_const.mul (i.core.extended.primitive.smooth.sub contDiffOn_const)

theorem axial_norm {x : E3} (hx : x ∈ i.Γ) : ‖i.B x‖ = i.b := by
  have h : ‖i.B x‖^2 = i.b^2 := (i.core.axial.strength_eq x hx).trans i.b2.symm
  nlinarith [norm_nonneg (i.B x),i.bp]

end Input

/-- A single orbit product simultaneously supports the Hamiltonian projection,
the signed relabeling of the full leaves and the relative defect estimates. -/
structure Product (i : Input) where
  x : E3
  W : Cover → E3
  q : Plane → ℝ
  j : Plane → ℝ
  Z : Plane → Plane
  G : ℝ → ℝ
  P : ℝ → ℝ
  δ : ℝ
  core : x ∈ i.Γ
  prod : IsOrbitProduct i.U i.Φ x W
  ham : HasHamiltonianProjection i.B i.K i.Ψ W q j Z
  speed : q 0 = i.A₀⁻¹
  pos : 0 < δ
  sG : ContDiffOn ℝ ∞ G (Ico 0 δ)
  sP : ContDiffOn ℝ ∞ P (Ico 0 δ)
  profiles : ∀ u ∈ solidCover, i.signed (W u) ∈ Ico 0 δ ∧
    angularPairing i.B i.K (W u) = G (i.signed (W u)) ∧ i.p (W u) = P (i.signed (W u))
  strict : ∀ u ∈ solidCover, u.2 ≠ 0 →
    0 < i.signed (W u) ∧ fderiv ℝ i.signed (W u) ≠ 0
  relative : HasRelativeDefectBounds i.U i.B i.Φ i.Ψ x
  leaves : ∃ t ∈ i.I, ∃ g : ℝ → ℝ, StrictMonoOn g (i.I ∩ Iic t) ∧
    ∀ u ∈ solidCover, W u ∉ i.Γ →
      i.s (W u) ∈ i.I ∩ Iic t ∧ i.signed (W u) = g (i.s (W u))

theorem product_exists (i : Input) : Nonempty (Product i) := by
  obtain ⟨x,hx⟩ := core_nonempty i.fill
  obtain ⟨t, ht, g, G, P, δ, hδ, hmono, _, hreg, hG, hP, hl⟩ :=
    signedLabel_of i.fill i.core i.sig (by decide)
  have horb : ∀ v, i.Φ v x ∈ interior (inside i.U i.Γ i.s t) :=
    fun v => (i.fill.enclosed t ht).2 (orbit_mem_core i.core hx v)
  have hxU := core_subset i.fill hx
  obtain ⟨W, hw, hwN⟩ := CoreAction.exists_orbitProduct' i.U i.Φ i.K i.eqm.isOpen
    i.act x hxU _ isOpen_interior horb
  obtain ⟨q,j,Z,h,hq⟩ := hamiltonianProjection_of i.fill i.core hx hw
  have hrel := (SingularDefectBounds.proof _ _ _ _ _ _ i.fill _ _ _ _ _ i.core.extended).2
    x hxU (i.core.critical _ hx) (i.sig.rank _ hx).le
  have hlab (u : Cover) (hu : u ∈ solidCover) (ho : W u ∉ i.Γ) :
      i.s (W u) ∈ i.I ∩ Iic t ∧ i.signed (W u) = g (i.s (W u)) := by
    have hh : W u ∈ inside i.U i.Γ i.s t := interior_subset (hwN ⟨u,hu,rfl⟩)
    have hle := Or.resolve_left hh ho
    refine ⟨⟨?_,hle.2⟩,(hreg _ ⟨hh,ho⟩).2.2⟩
    rw [← i.fill.label.image_eq]
    exact ⟨_,hle.1,rfl⟩
  refine ⟨⟨x,W,q,j,Z,G,P,δ,hx,hw,h,hq,hδ,hG,hP,fun u hu =>
    hl _ (interior_subset (hwN ⟨u,hu,rfl⟩)),?_,hrel.1,⟨t,ht,g,hmono,hlab⟩⟩⟩
  intro u hu hne
  have hoff : W u ∉ i.Γ := by
    intro hΓ
    rw [← i.core.orbit x hx] at hΓ
    obtain ⟨v,hv⟩ := hΓ
    have h0 : (0 : Plane) ∈ orbitDisk := by simp [orbitDisk]
    have he : W (v,0) = W u := by rw [product_shift hw h0, show W (0,0) = x from hw.base]; exact hv
    exact hne (((hw.fibers _ h0 _ hu).mp he).1.symm)
  have hr := hreg _ ⟨interior_subset (hwN ⟨u,hu,rfl⟩),hoff⟩
  exact ⟨hr.1,hr.2.1⟩

theorem origin : (0 : Plane) ∈ orbitDisk := by simp [orbitDisk]

theorem near : ∀ᶠ z in 𝓝 (0 : Plane), z ∈ orbitDisk := isOpen_orbitDisk.mem_nhds origin

namespace Product

variable {i : Input} (R : Product i)

theorem mem {z : Plane} (hz : z ∈ orbitDisk) (l : ℝ) : R.W (l,z) ∈ i.U :=
  product_mem R.prod (u := (l,z)) hz

theorem zero : R.W (0,0) = R.x := R.prod.base

theorem axis (l : ℝ) : R.W (l,0) = i.Φ l R.x := by rw [product_shift R.prod origin, R.zero]

theorem ws {z : Plane} (hz : z ∈ orbitDisk) (l : ℝ) : ContDiffAt ℝ ∞ R.W (l,z) :=
  R.prod.smooth.contDiffAt (isOpen_solidCover.mem_nhds hz)

def sec (z : Plane) := R.W (0,z)
def abscissa (z : Plane) := ‖i.B (R.sec z)‖ / i.b - 1
def height (z : Plane) := i.signed (R.sec z) / i.A₀
/-- Oriented density before the change of length. The factor ε handles a
negative primitive signature even if the original section reverses orientation. -/
def density (z : Plane) := i.ε * R.j z / (i.A₀ * i.b)

theorem sec_smooth : Smooth R.sec := by
  filter_upwards [near] with z hz
  exact (R.ws hz 0).comp z (contDiffAt_const.prodMk contDiffAt_id)

theorem base : R.sec 0 = R.x := R.zero

theorem abscissa_zero : R.abscissa 0 = 0 := by
  rw [abscissa,R.base,i.axial_norm R.core,div_self i.bp.ne',sub_self]

theorem height_zero : R.height 0 = 0 := by
  simp [height,Input.signed,R.base,i.core.value _ R.core]

theorem abscissa_smooth : Smooth R.abscissa := by
  filter_upwards [near,R.sec_smooth] with z hz hs
  have hb := i.eqm.field_smooth.contDiffAt (i.eqm.isOpen.mem_nhds (R.mem hz 0))
  exact (((hb.comp z hs).norm ℝ (i.eqm.nonzero _ (R.mem hz 0))).div_const i.b).sub contDiffAt_const

theorem height_smooth : Smooth R.height := by
  filter_upwards [near,R.sec_smooth] with z hz hs
  have h := i.signed_smooth.contDiffAt (i.eqm.isOpen.mem_nhds (R.mem hz 0))
  exact (h.comp z hs).div_const i.A₀

theorem density_smooth : Smooth R.density := by
  filter_upwards [near] with z hz
  exact (contDiffAt_const.mul (R.ham.density_smooth.contDiffAt
    (isOpen_orbitDisk.mem_nhds hz))).div_const _

theorem density_ne : R.density 0 ≠ 0 :=
  div_ne_zero (mul_ne_zero i.ep (R.ham.nonzero _ origin)) (mul_ne_zero i.ap.ne' i.bp.ne')

theorem height_nn : ∀ᶠ z in 𝓝 0, 0 ≤ R.height z := by
  filter_upwards [near] with z hz
  exact div_nonneg (R.profiles (0,z) hz).1.1 i.ap.le

theorem signed_eq {z : Plane} (hz : z ∈ orbitDisk) (l : ℝ) :
    i.signed (R.W (l,z)) = i.A₀ * R.height z := by
  rw [height, mul_div_cancel₀ _ i.ap.ne']
  unfold Input.signed
  rw [R.ham.primitive z hz l]; rfl

theorem norm_eq {z : Plane} (hz : z ∈ orbitDisk) (l : ℝ) :
    ‖i.B (R.W (l,z))‖ = i.b * (1 + R.abscissa z) := by
  have he : ‖i.B (R.W (l,z))‖^2 = ‖i.B (R.sec z)‖^2 := by
    rw [product_shift R.prod hz l]
    exact i.core.strength_invariant _ (R.mem hz 0) l
  have he' : ‖i.B (R.W (l,z))‖ = ‖i.B (R.sec z)‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he
  rw [he', abscissa, add_sub_cancel, mul_div_cancel₀ _ i.bp.ne']

/-- The projection on the second component has no critical points when the spatial
invariant is regular. -/
theorem invariant_regular {f : E3 → ℝ} {u : Cover} (hu : u ∈ solidCover)
    (hf : DifferentiableAt ℝ f (R.W u)) (hn : fderiv ℝ f (R.W u) ≠ 0)
    {k : Plane → ℝ} (he : (f ∘ R.W) =ᶠ[𝓝 u] k ∘ Prod.snd)
    (hk : DifferentiableAt ℝ k u.2) : fderiv ℝ k u.2 ≠ 0 := by
  intro h
  apply hn
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (R.prod.bijective_deriv u hu).2 v
  have hh := he.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp u hf (product_differentiableAt R.prod hu),
    fderiv_comp u hk differentiableAt_snd, h] at hh
  exact DFunLike.congr_fun hh w

theorem abscissa_regular : fderiv ℝ R.abscissa 0 ≠ 0 := by
  have h0 : R.W (0,0) ∈ i.Γ := R.zero.symm ▸ R.core
  have hn : fderiv ℝ (strengthSq i.B) (R.W (0,0)) ≠ 0 := by
    intro h
    have hg := gradient_eq_zero_of_fderiv h
    rw [i.core.axial.gradient_eq _ h0] at hg
    exact smul_ne_zero (mul_pos (by norm_num) i.core.axial.positive).ne'
      (norm_pos_iff.mp (i.core.curvature_pos _ h0)) hg
  have hf := ((contDiffOn_strengthSq i.fill).contDiffAt
    (i.eqm.isOpen.mem_nhds (R.mem origin 0))).differentiableAt (by simp)
  let k := fun z => (i.b * (1 + R.abscissa z))^2
  have he : (strengthSq i.B ∘ R.W) =ᶠ[𝓝 ((0,0) : Cover)] k ∘ Prod.snd := by
    filter_upwards [isOpen_solidCover.mem_nhds (show ((0,0) : Cover) ∈ solidCover from origin)]
      with u hu
    exact congrArg (fun x => x^2) (R.norm_eq hu u.1)
  have hd := (((R.abscissa_smooth.diff.hasFDerivAt.const_add (1:ℝ)).const_mul i.b).pow 2)
  intro hc
  apply R.invariant_regular origin hf hn he hd.differentiableAt
  change fderiv ℝ k 0 = 0
  have hh : fderiv ℝ k 0 = _ := hd.fderiv
  rw [hh,hc]
  simp

end Product

end
end QS.RankDisk.Gauge
