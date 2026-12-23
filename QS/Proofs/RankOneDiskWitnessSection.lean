module

public import QS.Proofs.RankOneDiskWitnessMeridian
public import QS.Lib.RankGaugeHamilton
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! Use the quotient area form of `RankOneDisk` at unit scale. Translate the ordinate
by a function of strength so the midplane becomes y = 0. This fixes the
remaining tilt in the radial branch as well. -/

@[expose] public section

namespace QS.RankOneDiskWitness

open RankDisk.Gauge CoreExample FillingExample RotationExample Filter Topology
open scoped ContDiff

noncomputable section

structure Setup (A : Axi) (p₀ : ℝ) where
  good : A.Good
  d0 : A.d0 1 = 0
  W : Set E3
  b : ℝ
  q_pos : ∀ x ∈ W, 0 < q x
  fill : IsAngularFilling W Γ (rankOneField A.psi) (fun x => p₀ - A.psi x) A.psi (Set.Ioo 0 b)
  core : HasCoreData W Γ (rankOneField A.psi) (fun x => p₀ - A.psi x) A.psi (Set.Ioo 0 b)
    (rotatePoint 0 north) (cross north) A.psi (fun _ => 1) (fun _ => 1) 1 1 0
  sig : HasPrimitiveSignature Γ (cross north) A.psi 1 1

variable {A : Axi} {p₀ : ℝ}

namespace Setup

variable (s : Setup A p₀)

def input : Input :=
  ⟨s.W, Γ, rankOneField A.psi, fun x => p₀ - A.psi x, A.psi, Set.Ioo 0 s.b,
    rotatePoint 0 north, cross north, A.psi, fun _ => 1, fun _ => 1, 1, 1, 0, 1,
    s.fill, s.core, s.sig⟩

theorem unit : s.input.b = 1 := Real.sqrt_one

theorem label (x : E3) : s.input.signed x = A.psi x := by
  change 1 * (A.psi x - 0) = _
  ring

/-- Keep the product of `RankOneDisk` and use the actual affine profiles on its entire interval. -/
theorem product :
    ∃ R : Product s.input, R.G = (fun _ => 1) ∧ R.P = (fun t => p₀ - t) := by
  obtain ⟨R⟩ := product_exists s.input
  refine ⟨{R with
    G := fun _ => 1
    P := fun t => p₀ - t
    sG := contDiffOn_const
    sP := contDiffOn_const.sub contDiffOn_id
    profiles := ?_ },rfl,rfl⟩
  intro v hv
  refine ⟨(R.profiles v hv).1, ?_, ?_⟩
  · have hq := s.q_pos (R.W v) (R.mem hv v.1)
    change inner ℝ (rankOneField A.psi (R.W v)) (cross north (R.W v)) = 1
    rw [Axi.rankOneField_eq s.good hq]
    exact Axi.pairing_field hq.ne'
  · rw [s.label]; rfl

end Setup

variable {s : Setup A p₀} {R : Product s.input} {T : Plane → Plane}

structure Coordinates (R : Product s.input) (T : Plane → Plane) : Prop where
  smooth : Smooth T
  zero : T 0 = 0
  strength : ∀ᶠ p in 𝓝 0, R.abscissa (T p) = p.1
  area : ∀ᶠ p in 𝓝 0, R.density (T p) * jac T p = 1

namespace Coordinates

theorem deriv (h : Coordinates R T) (v : Plane) :
    fderiv ℝ (R.sec ∘ T) 0 v = fderiv ℝ R.W (0,0) (0,fderiv ℝ T 0 v) := by
  have hs : HasFDerivAt R.sec
      ((fderiv ℝ R.W (0,0)).comp (ContinuousLinearMap.inr ℝ ℝ Plane)) 0 :=
    ((R.ws origin 0).differentiableAt (by simp)).hasFDerivAt.comp 0
      (hasFDerivAt_prodMk_right 0 0)
  rw [fderiv_comp 0 (by rw [h.zero]; exact R.sec_smooth.diff) h.smooth.diff,h.zero,hs.fderiv]
  rfl

theorem meridian (h : Coordinates R T) : Meridian A (R.sec ∘ T) := by
  have h0 : (R.sec ∘ T) 0 = R.x := by simp [h.zero, R.base]
  refine ⟨s.good,s.d0,R.sec_smooth.comp h.smooth h.zero,by rw [h0]; exact R.core,?_,?_⟩
  · filter_upwards [h.strength] with p hp
    change ‖s.input.B (R.sec (T p))‖ = _
    rw [Product.abscissa,s.unit,div_one] at hp
    rw [← hp,add_sub_cancel]
  · rw [h.deriv,h.deriv,h0,Shift.triple_map_disk]
    have hd : R.j 0 = quotientDensity s.input.B s.input.K R.W (0,0) := R.ham.density _ origin 0
    have hf : strengthSq s.input.B R.x = 1 := s.core.axial.strength_eq R.x R.core
    unfold quotientDensity at hd
    rw [R.zero,hf,one_mul] at hd
    have he := h.area.self_of_nhds
    rw [h.zero,Product.density,s.unit] at he
    change 1 * R.j 0 / (1 * 1) * jac T 0 = 1 at he
    rw [one_mul,one_mul,div_one,hd,mul_comm] at he
    exact he

theorem translate (h : Coordinates R T) {g : ℝ → ℝ} (hg : Smooth g) (h0 : g 0 = 0) :
    Coordinates R (T ∘ change 1 g) := by
  have hv := change_smooth hg 1
  have hv0 := change_zero h0 1
  have ht := hv.tend hv0
  refine ⟨h.smooth.comp hv hv0,by simp [hv0,h.zero],ht.eventually h.strength,?_⟩
  filter_upwards [hv, ht.eventually h.smooth, ht.eventually h.area, change_jac hg 1]
    with p hp ht' ha hj
  rw [jac_comp (ht'.differentiableAt (by simp)) (hp.differentiableAt (by simp)),hj,mul_one]
  exact ha

end Coordinates

private theorem midplane_graph {Z : Plane → ℝ} (hs : Smooth Z) (h0 : Z 0 = 0)
    (hy : part Y Z 0 = 1) :
    ∃ g : ℝ → ℝ, Smooth g ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, Z (x,g x) = 0 := by
  let F : Plane → Plane := fun p => (p.1,Z p)
  have hf : Smooth F := Filter.Eventually.mono hs fun _ h => contDiffAt_fst.prodMk h
  have hj : jac F 0 ≠ 0 := by rw [fst_jac hs.diff,hy]; exact one_ne_zero
  obtain ⟨G,hg,hg0,he⟩ := inverse hf (Prod.ext rfl h0) (det_inj hj)
  have ht : Tendsto (fun x : ℝ => (x,(0:ℝ))) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_const).tendsto 0
  refine ⟨fun x => (G (x,0)).2,?_,by simpa using! congrArg Prod.snd hg0,?_⟩
  · filter_upwards [ht.eventually hg] with x hx
    exact (hx.comp x (contDiffAt_id.prodMk contDiffAt_const)).snd
  · filter_upwards [ht.eventually he] with x hx
    have h1 : (G (x,0)).1 = x := congrArg Prod.fst hx
    rw [show (x,(G (x,0)).2) = G (x,0) from Prod.ext h1.symm rfl]
    exact congrArg Prod.snd hx

theorem coordinates (R : Product s.input) :
    ∃ T : Plane → Plane, Coordinates R T ∧ ∀ᶠ x : ℝ in 𝓝 0, (R.sec ∘ T) (x,0) 2 = 0 := by
  obtain ⟨T,ht,h0,he⟩ := area_coordinates R.abscissa_smooth R.abscissa_zero
    R.abscissa_regular R.density_smooth R.density_ne
  have h : Coordinates R T := ⟨ht,h0,he.mono (fun _ h => h.1),he.mono (fun _ h => h.2)⟩
  have hm := h.meridian
  obtain ⟨g,hg,hg0,hz⟩ := midplane_graph hm.sz hm.z0 hm.height_Y
  refine ⟨T ∘ change 1 g,h.translate hg hg0,?_⟩
  filter_upwards [hz] with x hx
  simpa only [z,Function.comp_apply,change,one_mul,zero_add] using hx

end
end QS.RankOneDiskWitness
