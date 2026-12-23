module

public import QS.Proofs.CoreZeroHighModes
public import QS.Proofs.CoreZeroReduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefect
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.CoreVariation
import QS.Proofs.CoreVariationBound
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.ZeroMomentFields

/-! Uniform unnormalized estimates on the rows discarded by the pressure calculation. The coefficient
and its inverse have no role in the estimates. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open Asymptotics

def mixedRow (S : Form) (u y : E3) := extD S y u (b.K y)
def flowRow (S : Form) (y : E3) := S y (b.K y)

def dL (f : E3 → ℂ) (x : E3) := fderiv ℝ f x (binormal b.B x)

/-- Remainder bounds at orders 14, 15 and 16. Here x and z are points, and u is a fixed unit
direction. -/
structure Remainder (w : Coeff) (z x : E3) (C : ℝ) : Prop where
  value : ∀ u : E3, ‖u‖ ≤ 1 → ‖w.S z x u‖ ≤ C * b.jets 14 z x
  first : ∀ u : E3, ‖u‖ ≤ 1 → ‖b.dL (fun y => w.S z y u) x‖ ≤ C * b.jets 15 z x
  curl : ‖extD (w.S z) x (normal b.B x) (binormal b.B x)‖ ≤ C * b.jets 15 z x
  angular : ‖b.flowRow (w.S z) x‖ ≤ C * (b.jets 14 z x * size b.Ψ x)
  angularL : ‖b.dL (b.flowRow (w.S z)) x‖ ≤
    C * (b.jets 15 z x * size b.Ψ x + b.jets 14 z x)
  mixed : ∀ u : E3, ‖u‖ ≤ 1 → ‖b.mixedRow (w.S z) u x‖ ≤
    C * (b.jets 15 z x * size b.Ψ x + b.jets 14 z x)
  mixedL : ∀ u : E3, ‖u‖ ≤ 1 → ‖b.dL (b.mixedRow (w.S z) u) x‖ ≤
    C * (b.jets 16 z x * size b.Ψ x + b.jets 15 z x)

theorem dL_smul (f : E3 → ℂ) (c : ℂ) (x : E3) : b.dL (c • f) x = c * b.dL f x := by
  rw [dL,dL,fderiv_const_smul_field]
  rfl

theorem flow_smul (S : Form) (c : ℂ) : b.flowRow (c • S) = c • b.flowRow S := rfl

theorem ext_smul (S : Form) (c : ℂ) (x u v : E3) :
    extD (c • S) x u v = c * extD S x u v := by
  have d : fderiv ℝ (c • S) = c • fderiv ℝ S :=
    fderiv_const_smul_field (𝕜 := ℝ) (f := S) c
  rw [extD,extD,d,mul_sub]
  rfl

theorem mixed_smul (S : Form) (c : ℂ) (u : E3) :
    b.mixedRow (c • S) u = c • b.mixedRow S u :=
  funext fun _ => ext_smul _ _ _ _ _

variable {b} {w : Coeff} {z p : ℕ → E3} {C : ℝ}

theorem split_two {f r s : Scalar} (cp : 0 ≤ C)
    (h : ∀ j, ‖f j‖ ≤ C * (‖r j‖ + ‖s j‖)) : TwoRows f r s := by
  let g := fun j => if ‖s j‖ ≤ ‖r j‖ then f j else 0
  refine ⟨g, f-g, by abel,IsBigO.of_bound (2*C) ?_,IsBigO.of_bound (2*C) ?_⟩
  · filter_upwards with j
    unfold g
    split
    · exact (h j).trans (by nlinarith)
    · rw [norm_zero]
      positivity
  · filter_upwards with j
    rw [Pi.sub_apply]
    unfold g
    split
    · rw [sub_self,norm_zero]
      positivity
    · rw [sub_zero]
      exact (h j).trans (by nlinarith)

theorem norm_jet (b : Background) (z p : ℕ → E3) (n j : ℕ) :
    ‖b.relJet z p n j‖ = ‖b.factor z p j‖ * b.jets n (z j) (p j) := by
  rw [relJet,norm_mul,Complex.norm_real,jets,Real.norm_of_nonneg (CoreVariation.jetNorm_nonneg _)]

theorem put_factor {a b C : ℝ} {v c : ℂ} (h : ‖v‖ ≤ C * (a + b)) :
    ‖c*v‖ ≤ C * (‖c‖*a + ‖c‖*b) := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq (by ring)

theorem scale_jet {a C : ℝ} {v c : ℂ} (h : ‖v‖ ≤ C * a) :
    ‖c*v‖ ≤ C * (‖c‖*a) := by
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg c)).trans_eq (by ring)

theorem normalize_bounds (cp : 0 ≤ C) (h : ∀ j, b.Remainder w (z j) (p j) C) :
    (b.trial p (b.normalized w z p)).Lower (b.sizes p)
      (b.relJet z p 14) (b.relJet z p 15) (b.relJet z p 16) := by
  let c := b.factor z p
  constructor
  · intro u hu
    refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
    rw [norm_jet]
    exact scale_jet (c := c j) ((h j).value _ (slot_le hu j))
  · intro u hu
    refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
    change ‖b.dL (c j • (fun y => w.S (z j) y (u j))) (p j)‖ ≤ _
    rw [dL_smul,norm_jet]
    exact scale_jet ((h j).first _ (slot_le hu j))
  · refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
    change ‖extD (c j • w.S (z j)) (p j) (normal b.B (p j)) (binormal b.B (p j))‖ ≤ _
    rw [ext_smul,norm_jet]
    exact scale_jet (h j).curl
  · refine IsBigO.of_bound C (Eventually.of_forall fun j => ?_)
    change ‖c j * b.flowRow (w.S (z j)) (p j)‖ ≤ _
    rw [Pi.mul_apply,norm_mul _ (b.sizes p j),norm_jet,norm_sizes,mul_assoc ‖b.factor z p j‖]
    exact scale_jet (h j).angular
  · refine split_two cp fun j => ?_
    change ‖b.dL (b.flowRow (c j • w.S (z j))) (p j)‖ ≤ _
    rw [flow_smul,dL_smul,Pi.mul_apply,norm_mul _ (b.sizes p j),norm_jet,norm_jet,
      norm_sizes,mul_assoc ‖b.factor z p j‖]
    exact put_factor (h j).angularL
  · intro u hu
    refine split_two cp fun j => ?_
    change ‖b.mixedRow (c j • w.S (z j)) (u j) (p j)‖ ≤ _
    rw [mixed_smul,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,norm_mul _ (b.sizes p j),norm_jet,
      norm_jet,norm_sizes,mul_assoc ‖b.factor z p j‖]
    exact put_factor ((h j).mixed _ (slot_le hu j))
  · intro u hu
    refine split_two cp fun j => ?_
    change ‖b.dL (b.mixedRow (c j • w.S (z j)) (u j)) (p j)‖ ≤ _
    rw [mixed_smul,dL_smul,Pi.mul_apply,norm_mul _ (b.sizes p j),norm_jet,norm_jet,
      norm_sizes,mul_assoc ‖b.factor z p j‖]
    exact put_factor ((h j).mixedL _ (slot_le hu j))

end

end QS.CoreZero.Background
end

/-! Use only a pointwise finite derivative bound for the response of the principal form. The size,
phase and differentiated drift estimates are consequences. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open Asymptotics

def angularResponse (w : Coeff) (u x : E3) :=
  fderiv ℝ w.Ω x (b.K x) u + w.Ω x (fderiv ℝ b.K x u)

/-- Rigid covariance expressed by the finite order bound it needs.
Here u is constant in the derivative and the fit stays fixed at z. -/
def Response (W : Set E3) (w : Coeff) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z ∈ W, ∀ x ∈ W, ∀ R : ℝ, 0 ≤ R →
    (∀ n : ℕ, n ≤ 13 → ‖iteratedFDeriv ℝ n (b.K - fit b.K z) x‖ ≤ R) →
    ∀ u : E3, ‖u‖ ≤ 1 →
      ‖b.angularResponse w u x‖ + ‖fderiv ℝ (b.angularResponse w u) x (binormal b.B x)‖ ≤ C * R

structure Elimination (W : Set E3) (w : Coeff) : Prop where
  local_eq : ∀ z ∈ W, ∀ x ∈ W, AmplitudeAt (shear b.B) (b.amplitude z) w.Ω (w.S z) x
  spin : SpinRow b W w
  unit : ∀ x ∈ b.Γ, w.A x ≠ 0
  leading : ∀ x ∈ b.Γ, w.Ω x (normal b.B x) ≠ 0
  direction : ∃ d : E3 → ℂ, (∀ x ∈ b.Γ, ContinuousAt d x) ∧ ∀ x ∈ W,
    w.Ω x (binormal b.B x) - Complex.I * w.Ω x (normal b.B x) = d x * shear b.B x
  response : b.Response W w
  lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ W, ∀ x ∈ W, b.Remainder w z x C

variable {b} {W : Set E3} {z : ℕ → E3} {d t : ℕ → ℝ} {w : Coeff} {C : ℝ}

theorem Elimination.expansion (h : b.Elimination W w) (hw : b.Ready W) : b.Expansion W w := by
  obtain ⟨a,P,Q,p,_,k⟩ := h.spin
  refine ⟨h.local_eq,fun x hx => (h.local_eq x (hw.around hx) x (hw.around hx)).principal,
    fun x hx => a.contDiffAt (hw.open_fit.mem_nhds (hw.around hx)),
    h.unit,h.leading,h.direction,P,fun _ hx => p.continuousOn.continuousAt
      (hw.open_fit.mem_nhds (hw.around hx)),?_⟩
  intro x hx eq
  simpa only [eq,Complex.ofReal_zero,mul_zero,add_zero] using! k x hx

theorem Elimination.cartan (h : b.Elimination W w) (hw : b.Ready W) {x : E3} (hx : x ∈ W)
    (u : E3) :
    fderiv ℝ (CoreZero.spin b w) x u - extD w.Ω x u (b.K x) = b.angularResponse w u x := by
  have a := (h.local_eq x hx x hx).principal.differentiableAt (by simp)
  have k := hw.setting.dK (hw.within hx)
  unfold CoreZero.spin angularResponse extD
  rw [fderiv_clm_apply a k,add_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply]
  ring

theorem Elimination.cartanL (h : b.Elimination W w) (hw : b.Ready W) {x : E3} (hx : x ∈ W)
    (u : E3) :
    fderiv ℝ (fun y => fderiv ℝ (CoreZero.spin b w) y u) x (binormal b.B x) -
      fderiv ℝ (fun y => extD w.Ω y u (b.K y)) x (binormal b.B x) =
      fderiv ℝ (b.angularResponse w u) x (binormal b.B x) := by
  have a := (h.local_eq x hx x hx).principal
  have k := hw.setting.generator_smooth.contDiffAt (hw.setting.isOpen.mem_nhds (hw.within hx))
  have s : ContDiffAt ℝ ∞ (CoreZero.spin b w) x := a.clm_apply k
  have f := ((s.fderiv_right (m := 1) (by simp)).differentiableAt
    (by simp)).clm_apply (differentiableAt_const u)
  have y := (a.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have dk := k.differentiableAt (by simp)
  have du := differentiableAt_const (𝕜 := ℝ) (x := x) u
  have g : DifferentiableAt ℝ (fun p => extD w.Ω p u (b.K p)) x :=
    ((y.clm_apply du).clm_apply dk).sub ((y.clm_apply dk).clm_apply du)
  have eq : (fun p => fderiv ℝ (CoreZero.spin b w) p u - extD w.Ω p u (b.K p)) =ᶠ[𝓝 x]
      b.angularResponse w u := by
    filter_upwards [hw.open_fit.mem_nhds hx] with y hy
    exact h.cartan hw hy u
  rw [← eq.fderiv_eq,fderiv_fun_sub f g,sub_apply]

theorem Elimination.covariant (h : b.Elimination W w) (hw : b.Ready W) (hs : b.SmallFit W)
    (hz : b.Departing W z) (hg : b.Gain z d C) (ht : Phases t) :
    let p := b.atPhase z t
    (b.trial p (b.normalized w z p)).Covariant (b.sizes p) := by
  intro p
  let v := b.normalized w z p
  let r := b.trial p v
  have hc := hz.crit t ht
  obtain ⟨D,hd,limit⟩ := h.response
  obtain ⟨A,ha,m⟩ := hz.mass_bound hw
  let q : Scalar := fun j => (d j : ℂ)
  have f : q =O[atTop] b.sizes p := (hg.delta ht v).trans (hg.small ht v)
  have l := f.trans hc.bounded
  have u : (q*q*(q*q)) =O[atTop] b.sizes p :=
    Scale.right (Scale.right f l) (Scale.left l l)
  have est (X : ℕ → E3) (a : r.transverse X) :
      r.lie X =O[atTop] b.sizes p ∧ r.lie' X =O[atTop] b.sizes p := by
    have e : ∀ᶠ j in atTop, ‖r.lie X j‖ + ‖r.lie' X j‖ ≤ D * C * A * ‖(q*q*(q*q)) j‖ := by
      filter_upwards [m] with j hj
      have cp := hg.pos
      have dp := hg.nz j
      have n := limit _ (hz.base j) _ (hc.mem j).1 (C*d j^4*A) (by positivity)
        (fun k hk => (hg.rigid j _ (ht j) _ hk).trans
          (mul_le_mul_of_nonneg_left hj (by positivity))) (X j) (slot_le a j)
      have y : r.lie X j = b.angularResponse w (X j) (p j) := h.cartan hw (hc.mem j).1 (X j)
      have z' : r.lie' X j = fderiv ℝ (b.angularResponse w (X j)) (p j) (binormal b.B (p j)) :=
        h.cartanL hw (hc.mem j).1 (X j)
      rw [y,z']
      simp only [q,Pi.mul_apply,norm_mul,Complex.norm_real,Real.norm_of_nonneg dp.le]
      exact n.trans_eq (by ring)
    exact ⟨(IsBigO.of_bound (D*C*A) (e.mono fun _ hj =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans hj)).trans u,
      (IsBigO.of_bound (D*C*A) (e.mono fun _ hj =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans hj)).trans u⟩
  have k := hg.covariance hw hs hz ht v
  exact ⟨k.1,k.2,fun X a => (est X a).1,fun X a => (est X a).2⟩

theorem Elimination.estimates (h : b.Elimination W w) (hw : b.Ready W) (hs : b.SmallFit W) :
    b.Estimates W w := by
  obtain ⟨C,cp,l⟩ := h.lower
  refine ⟨h.expansion hw,?_,fun _ hz _ _ hg _ ht => h.covariant hw hs hz hg ht,?_⟩
  · intro z hz t ht
    exact normalize_bounds cp fun j => l _ (hz.base j) _ ((hz.crit t ht).mem j).1
  intro p hp v
  let c : Frame := ⟨b,W,hw,hs,p,hp⟩
  exact c.drift_bound h.spin v

end

end QS.CoreZero.Background
end
