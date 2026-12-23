module

public import QS.Proofs.FlatFrontierFixedPressure
public import QS.Proofs.FlatFrontierFixedStrainRows
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Linear combinations in physical space. A term lies in a given
estimate class after projecting. Quadratic remainders lie in every class
used in the argument. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip
open scoped ContDiff

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} (hle : ε ≤ d.ε)
    {n : ℤ} {P : Budget} {δ : ℝ} {a b g j : Scalar} {f : Field}
    {U : Field → Prop} (hu : Linear ε d.L U)

namespace Invariant

theorem add (ha : Invariant d a) (hb : Invariant d b) :
    Invariant d (fun x => a x + b x) :=
  ⟨ha.smooth.add hb.smooth,fun x h φ => congrArg₂ (·+·) (ha.inv x h φ) (hb.inv x h φ)⟩

theorem sub (ha : Invariant d a) (hb : Invariant d b) :
    Invariant d (fun x => a x - b x) :=
  ⟨ha.smooth.sub hb.smooth,fun x h φ => congrArg₂ (·-·) (ha.inv x h φ) (hb.inv x h φ)⟩

theorem mul (ha : Invariant d a) (hb : Invariant d b) :
    Invariant d (fun x => a x * b x) :=
  ⟨ha.smooth.mul hb.smooth,fun x h φ => congrArg₂ (·*·) (ha.inv x h φ) (hb.inv x h φ)⟩

theorem neg (ha : Invariant d a) : Invariant d (fun x => -a x) :=
  ⟨ha.smooth.neg,fun x h φ => congrArg Neg.neg (ha.inv x h φ)⟩

theorem const (a : ℝ) : Invariant d (fun _ => a) := ⟨contDiffOn_const,fun _ _ _ => rfl⟩

end Invariant

include hv

theorem inv_k : Invariant d d.frame.k :=
  ⟨hv.regular.smooth_k,fun _ => hv.regular.inv_k⟩
theorem inv_ell : Invariant d d.frame.ℓ :=
  ⟨hv.regular.smooth_ell,fun _ => hv.regular.inv_ell⟩
theorem inv_q : Invariant d d.frame.q :=
  ⟨hv.regular.smooth_q,fun _ => hv.regular.inv_q⟩
theorem inv_t : Invariant d d.frame.t :=
  ⟨hv.regular.smooth_t,fun _ => hv.regular.inv_t⟩
theorem inv_z : Invariant d d.frame.z :=
  ⟨hv.regular.smooth_z,fun _ => hv.regular.inv_z⟩
theorem inv_rho : Invariant d d.frame.ρ :=
  ⟨hv.regular.smooth_rho,fun x _ => hv.regular.inv_rho x⟩
theorem inv_L : Invariant d d.frame.L :=
  ⟨hv.regular.smooth_L,fun _ => hv.regular.inv_L⟩
theorem inv_ω : Invariant d d.frame.pitch :=
  ⟨hv.regular.smooth_omega,fun _ => hv.regular.inv_pitch⟩
theorem inv_η : Invariant d d.frame.η := (inv_L hv).mul (inv_ω hv)
theorem inv_TL : Invariant d (along d.frame.T d.frame.L) :=
  ⟨hv.regular.smooth_along hv.regular.smooth_T hv.regular.smooth_L,fun _ hx =>
    hv.regular.inv_along hv.regular.smooth_L (inv_L hv).inv hx (hv.regular.equiv_T hx)⟩
theorem inv_XL : Invariant d (along d.frame.X d.frame.L) :=
  ⟨hv.regular.smooth_along hv.regular.smooth_X hv.regular.smooth_L,fun _ hx =>
    hv.regular.inv_along hv.regular.smooth_L (inv_L hv).inv hx (hv.regular.equiv_X hx)⟩
theorem inv_qY : Invariant d (qY d) :=
  ⟨(contDiffOn_const.add (inv_η hv).smooth).neg.div_const _,fun x hx φ => by
    simp only [qY,(inv_η hv).inv x hx φ]⟩

theorem inv_rho_sq : Invariant d (fun x => (d.frame.ρ x ^ 2)⁻¹) :=
  ⟨(hv.regular.smooth_rho.pow 2).inv
    (fun _ hx => pow_ne_zero _ (hv.regular.rho_pos hx).ne'),
    fun x hx φ => by rw [(inv_rho hv).inv _ hx φ]⟩

structure Term (d : FlatCollar) (n : ℤ) (U : Field → Prop) (g : Scalar) : Prop where
  smooth : ContDiffOn ℝ ∞ g d.regularSet
  bound : U (d.fieldMode g n)

theorem term_quad (hp : Pays d δ P) (hn : n ≠ 0) (ha : Accepts ε d.L P U)
    (hq : Quad d g) (he : ε ≤ d.ε) : Term d n U g :=
  ⟨hq.smooth, ha.error (field_period hv he hq.smooth n) (hp.physical hn hv (hq.bound hv))⟩

include hle hu

theorem Projects.term (hg : Projects d n g f) (hf : U f) : Term d n U g :=
  ⟨hg.smooth,hu.replace hf (field_period hv hle hg.smooth n) hg.proj⟩

namespace Term

theorem mul (hg : Term d n U g) (ha : Invariant d a) : Term d n U (fun x => a x * g x) :=
  ((projects hg.smooth n).mul hv ha).term hv hle hu (hu.mul (reg_value hv hle ha.smooth) hg.bound)

theorem add (hg : Term d n U g) (hj : Term d n U j) : Term d n U (fun x => g x + j x) :=
  ((projects hg.smooth n).add hv (projects hj.smooth n)).term hv hle hu (hu.add hg.bound hj.bound)

theorem sub (hg : Term d n U g) (hj : Term d n U j) : Term d n U (fun x => g x - j x) :=
  ((projects hg.smooth n).sub hv (projects hj.smooth n)).term hv hle hu (hu.sub hg.bound hj.bound)

theorem neg (hg : Term d n U g) : Term d n U (fun x => -g x) := by
  have hn := hg.mul hv hle hu (Invariant.const (-1))
  simpa only [neg_one_mul] using hn

theorem R (hg : Term d n U g) (hn : n ≠ 0) : Term d n U (along d.frame.R g) :=
  ((projects hg.smooth n).R hv hn).term hv hle hu
    (hu.mul (f := D n) (SmoothPeriod.const _) hg.bound)

omit hle in
theorem projects_bound (hg : Term d n U g) (hj : Projects d n j f)
    (hr : SmoothPeriod ε d.L f) (he : EqOn j g d.regularSet) : U f := by
  have ht := hj.congr hv hg.smooth (he.symm)
  exact hu.replace hg.bound hr ht.proj.symm

end Term
end QS.FlatFixed
