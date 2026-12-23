module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import QS.Proofs.CoreZeroCombine
public import QS.Proofs.CoreZeroJetZero
public import QS.Proofs.CoreZeroModal
public import QS.Proofs.CoreZeroReduction
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefect
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.AngularDefectFlow
import QS.Proofs.AxialStrengthLeaves
import QS.Proofs.CoreZeroTubular
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.ZeroMomentFields

/-! Quantitative rotation estimates. Both the value and one L derivative cost the same arbitrary
scale. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

structure Tiny (g : Scalar) (f : E3 → E) : Prop where
  smooth : c.Smooth f
  val : c.test f =O[atTop] g
  diff : c.test (D c.L f) =O[atTop] g

structure JetCost (g : Scalar) : Prop where
  skew : c.Tiny g c.loss
  hess : c.Tiny g (fderiv ℝ c.dk)

namespace Tiny

variable {c} {g : Scalar} {f k : E3 → E}

theorem congr (h : c.Tiny g f) (e : EqOn f k c.patch) : c.Tiny g k := by
  refine ⟨h.smooth.congr e.symm,?_,?_⟩
  · rw [← c.test_eq e]
    exact h.val
  · rw [← c.test_deriv_eq c.L e]
    exact h.diff

theorem add (h : c.Tiny g f) (l : c.Tiny g k) : c.Tiny g (f+k) := by
  refine ⟨h.smooth.add l.smooth,h.val.add l.val,?_⟩
  rw [c.test_eq (fun _ hx => c.d_sum c.L h.smooth l.smooth _ hx)]
  exact h.diff.add l.diff

theorem sub (h : c.Tiny g f) (l : c.Tiny g k) : c.Tiny g (f-k) := by
  refine ⟨h.smooth.sub l.smooth,h.val.sub l.val,?_⟩
  rw [c.test_eq (fun _ hx => c.d_diff c.L h.smooth l.smooth _ hx)]
  exact h.diff.sub l.diff

theorem post (h : c.Tiny g f) (a : E →L[ℝ] F) : c.Tiny g (a ∘ f) := by
  refine ⟨a.contDiff.comp_contDiffOn h.smooth,c.post_bound a h.val,?_⟩
  rw [c.test_eq (c.d_post a h.smooth c.L)]
  exact c.post_bound a h.diff

theorem eval {a : E3 → E →L[ℝ] F} (h : c.Tiny g a) (hf : c.Smooth f) :
    c.Tiny g (fun x => a x (f x)) := by
  refine ⟨h.smooth.clm_apply hf,c.apply_bound h.val hf,?_⟩
  have he : EqOn (D c.L (fun x => a x (f x)))
      ((fun x => D c.L a x (f x)) + (fun x => a x (D c.L f x))) c.patch := by
    intro x hx
    simp [D,fderiv_clm_apply (c.df h.smooth hx) (c.df hf hx),add_comm]
  rw [c.test_eq he]
  exact (c.apply_bound h.diff hf).add (c.apply_bound h.val (c.dir hf c.sL))

theorem smul {a : RF} (h : c.Tiny g a) (hf : c.Smooth f) : c.Tiny g (a • f) :=
  (h.post (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)).eval hf

theorem scale {a : RF} (h : c.Tiny g f) (ha : c.Smooth a) : c.Tiny g (a • f) :=
  (h.post (ContinuousLinearMap.lsmul ℝ ℝ).flip).eval ha

theorem inner {X Y : VF} (h : c.Tiny g X) (s : c.Smooth Y) : c.Tiny g (dot X Y) :=
  (h.post (innerSL ℝ)).eval s

theorem inner' {X Y : VF} (h : c.Tiny g X) (s : c.Smooth Y) : c.Tiny g (dot Y X) :=
  (h.inner s).congr fun _ _ => real_inner_comm _ _

theorem dir {X : VF} (h : c.Tiny g X) (s : c.Smooth f) : c.Tiny g (D X f) :=
  by
    let L : E3 →L[ℝ] (E3 →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E
    have a : c.Smooth (fderiv ℝ f) := s.fderiv_of_isOpen c.op (by simp)
    have r := (h.post L).eval a
    exact r

end Tiny

end

end QS.CoreZero.Frame
end

/-! Angular transport for the magnetic field, unit tangent and the derivatives of both. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {X Y : VF} {x : E3} {g : Scalar}

def turn (X : VF) := D c.b.K X - fun x => cross (c.axisField x) (X x)

theorem tdot (s : c.Smooth X) (u : c.Smooth Y) (hx : x ∈ c.patch) :
    D c.b.K (dot X Y) x = dot X (c.turn Y) x + dot (c.turn X) Y x := by
  rw [c.d_dot _ s u hx]
  simp only [dot,turn,Pi.sub_apply,inner_sub_left,inner_sub_right]
  rw [real_inner_comm (Y x) (cross _ _),inner_cross_skew]
  ring

theorem tscale {a : RF} (s : c.Smooth a) (u : c.Smooth X) (hx : x ∈ c.patch) :
    c.turn (a • X) x = a x • c.turn X x + D c.b.K a x • X x := by
  change fderiv ℝ (a • X) x (c.b.K x) - cross (c.axisField x) (a x • X x) = _
  simp only [turn,Pi.sub_apply,D,cross_smul_right,
    fderiv_smul (c.df s hx) (c.df u hx),add_apply,smul_apply,ContinuousLinearMap.smulRight_apply]
  module

theorem speedInv_killed (hx : x ∈ c.patch) : D c.b.K (c.speed⁻¹) x = 0 := by
  have q := c.hw.setting.strength_killed _ (c.hw.within hx.1)
  have e : strengthSq c.b.B = c.speed * c.speed := funext fun y => sq _
  rw [e,fderiv_mul (c.df c.sSpeed hx) (c.df c.sSpeed hx)] at q
  simp only [add_apply,smul_apply,smul_eq_mul,← two_mul,mul_eq_zero] at q
  have d : fderiv ℝ c.speed x (c.b.K x) = 0 := (q.resolve_left two_ne_zero).resolve_left (c.speed_ne hx)
  have e' := ((hasDerivAt_inv (c.speed_ne hx)).hasFDerivAt.comp x
    (c.df c.sSpeed hx).hasFDerivAt).fderiv
  change fderiv ℝ (Inv.inv ∘ c.speed) x (c.b.K x) = 0
  rw [e',ContinuousLinearMap.comp_apply,d,map_zero]

theorem B_exact : EqOn (D c.b.K c.b.B) (D c.b.B c.b.K) c.patch :=
  fun _ hx => (c.hw.setting.fderiv_generator_field (c.hw.within hx.1)).symm

theorem T_exact : EqOn (D c.b.K c.T) (D c.T c.b.K) c.patch := by
  intro x hx
  have s : c.Smooth (c.speed⁻¹) := c.sSpeed.inv fun _ h => c.speed_ne h
  change fderiv ℝ (c.speed⁻¹ • c.b.B) x (c.b.K x) =
    fderiv ℝ c.b.K x ((c.speed x)⁻¹ • c.b.B x)
  have h : fderiv ℝ (c.speed⁻¹) x (c.b.K x) = 0 := c.speedInv_killed hx
  have b : fderiv ℝ c.b.B x (c.b.K x) = fderiv ℝ c.b.K x (c.b.B x) := c.B_exact hx
  rw [fderiv_smul (c.df s hx) (c.df c.sB hx)]
  simp only [add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,map_smul,Pi.inv_apply,h,
    zero_smul,add_zero,b]

namespace JetCost

variable {c}

theorem turn_of (h : c.JetCost g) (s : c.Smooth X)
    (a : EqOn (D c.b.K X) (D X c.b.K) c.patch) : c.Tiny g (c.turn X) := by
  apply (h.skew.eval s).congr
  intro x hx
  change c.loss x (X x) = _
  rw [c.loss_eq x X,← a hx]
  rfl

theorem deriv (h : c.JetCost g) (s : c.Smooth X) (t : c.Tiny g (c.turn X))
    (u : c.Smooth Y) (a : EqOn (D c.b.K Y) (D Y c.b.K) c.patch) :
    c.Tiny g (c.turn (D X Y)) := by
  have d : c.Tiny g (bracket c.b.K X) := by
    refine (t.sub (h.skew.eval s)).congr ?_
    intro x _
    simp only [bracket,turn,Pi.sub_apply,c.loss_eq x X]
    module
  refine ((((h.hess.eval s).eval u).add (h.skew.eval (c.dir u s))).add (d.dir u)).congr ?_
  intro x hx
  have k : D c.b.K (D X Y) x - D X (D c.b.K Y) x = D (bracket c.b.K X) Y x := by
    rw [c.d_D _ s u hx,c.d_D _ c.sK u hx,
      (u.contDiffAt (c.op.mem_nhds hx)).isSymmSndFDerivAt (by simp) (c.b.K x) (X x)]
    simp [bracket,D]
  rw [c.d_eq X a hx,c.d_D _ u c.sK hx] at k
  rw [Pi.add_apply,Pi.add_apply,c.loss_eq x (D X Y),turn,Pi.sub_apply,
    sub_eq_iff_eq_add.mp k]
  unfold dk
  module

end JetCost

end

end QS.CoreZero.Frame
end

/-! Projection onto the unit normal discards the longitudinal derivative of the curvature norm. The
angular derivative of the shear is then a bounded multiple of the rotation error through three
derivatives. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {X Y : VF} {x : E3} {g : Scalar}

theorem tnorm (s : c.Smooth X) (u : ∀ x ∈ c.patch, inner ℝ (X x) (X x) = 1)
    (hx : x ∈ c.patch) : inner ℝ (X x) (c.turn X x) = 0 := by
  have a := c.tdot s s hx
  have e : EqOn (dot X X) (fun _ => 1) c.patch := fun _ hp => u _ hp
  rw [c.d_eq _ e hx,show D c.b.K (fun _ => (1:ℝ)) x = 0 from by simp [D],
    dot,dot,real_inner_comm (X x) (c.turn X x)] at a
  linarith

theorem sk_eq (u v : E3) : sk u v = cross u v := crossLeftCLM_apply _ _

theorem tcross (s : c.Smooth X) (u : c.Smooth Y) (hx : x ∈ c.patch) :
    c.turn (fun y => cross (X y) (Y y)) x =
      cross (c.turn X x) (Y x) + cross (X x) (c.turn Y x) := by
  have d : D c.b.K (fun y => cross (X y) (Y y)) x =
      cross (D c.b.K X x) (Y x) + cross (X x) (D c.b.K Y x) := by
    have k : (fun y => cross (X y) (Y y)) = (fun y => (sk ∘ X) y (Y y)) :=
      funext fun y => (sk_eq _ _).symm
    rw [D,k]
    rw [fderiv_clm_apply (sk.differentiableAt.comp x (c.df s hx)) (c.df u hx),
      fderiv_comp x sk.differentiableAt (c.df s hx),ContinuousLinearMap.fderiv]
    simp [sk_eq,D,add_comm]
  rw [turn,Pi.sub_apply,d,turn,turn,Pi.sub_apply,Pi.sub_apply,cross_sub_left,cross_sub_right',
    cross_cross_eq_left,cross_cross_eq,cross_cross_eq]
  simp only [real_inner_comm (Y x) (X x),real_inner_comm (c.axisField x) (X x),
    real_inner_comm (Y x) (c.axisField x)]
  module

namespace JetCost

variable {c}

theorem T (h : c.JetCost g) : c.Tiny g (c.turn c.T) := h.turn_of c.sT c.T_exact

theorem N (h : c.JetCost g) : c.Tiny g (c.turn c.N) := by
  let r := fun x => ‖fieldCurvature c.b.B x‖
  have s : c.Smooth (fieldCurvature c.b.B) := c.dir c.sT c.sT
  have a : c.Smooth (r⁻¹) := (s.norm ℝ (fun _ hx => hx.2)).inv (fun _ hx => norm_ne_zero_iff.mpr hx.2)
  have z : c.Tiny g (c.turn (fieldCurvature c.b.B)) := h.deriv c.sT h.T c.sT c.T_exact
  have b := z.scale a
  refine (b.sub ((b.inner' c.sN).smul c.sN)).congr ?_
  intro x hx
  let U := (r⁻¹ • c.turn (fieldCurvature c.b.B)) x
  have aux : fieldCurvature c.b.B x = r x • c.N x :=
    (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx.2) _).symm
  let d := D c.b.K (r⁻¹) x * r x
  have k : c.turn c.N x = U + d • c.N x := by
    have y : c.N = r⁻¹ • fieldCurvature c.b.B := rfl
    rw [y,c.tscale a s hx]
    change U + D c.b.K (r⁻¹) x • fieldCurvature c.b.B x = U + d • c.N x
    rw [aux,smul_smul]
  have t := c.tnorm c.sN (fun _ hv => c.NN hv) hx
  rw [k,inner_add_right,real_inner_smul_right,c.NN hx,mul_one] at t
  change U - inner ℝ (c.N x) U • c.N x = c.turn c.N x
  rw [k,show inner ℝ (c.N x) U = -d by linarith,neg_smul,sub_neg_eq_add]

theorem L (h : c.JetCost g) : c.Tiny g (c.turn c.L) := by
  refine (((h.T.post sk).eval c.sN).add ((h.N.post sk.flip).eval c.sT)).congr ?_
  intro x hx
  simp only [Pi.add_apply,Function.comp_apply,ContinuousLinearMap.flip_apply,sk_eq]
  exact (c.tcross c.sT c.sN hx).symm

theorem slot (h : c.JetCost g) (sx : c.Smooth X) (sy : c.Smooth Y)
    (a : c.Tiny g (c.turn X)) (b : c.Tiny g (c.turn Y)) :
    c.Tiny g (D c.b.K (dot X (D Y c.b.B))) :=
  (((h.deriv sy b c.sB c.B_exact).inner' sx).add (a.inner (c.dir c.sB sy))).congr
    fun _ hx => (c.tdot sx (c.dir c.sB sy) hx).symm

theorem spinBound (h : c.JetCost g) : c.Tiny g (D c.b.K (shear c.b.B)) := by
  have r : c.Tiny g (D c.b.K c.rePart) :=
    ((h.slot c.sN c.sN h.N h.N).sub (h.slot c.sL c.sL h.L h.L)).congr
      fun _ hx => (c.d_sub _ (c.prod c.sN (c.dir c.sB c.sN)) (c.prod c.sL (c.dir c.sB c.sL)) hx).symm
  have i : c.Tiny g (D c.b.K c.imPart) :=
    ((h.slot c.sN c.sL h.N h.L).add (h.slot c.sL c.sN h.L h.N)).congr
      fun _ hx => (c.d_add _ (c.prod c.sN (c.dir c.sB c.sL)) (c.prod c.sL (c.dir c.sB c.sN)) hx).symm
  refine ((r.post Complex.ofRealCLM).add
    (i.post (Complex.I • Complex.ofRealCLM))).congr ?_
  intro x hx
  exact (c.first_shear hx (c.b.K x)).symm

end JetCost

end

end QS.CoreZero.Frame
end

/-! The Cartesian jet norms for the fitted variations are jointly continuous, hence bounded on
compact sets. No estimate for pressure harmonics enters here. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background

namespace Patch

variable (c : Patch)

def Urow (p : Pair) := varU c.b.B c.b.K (c.o p) (c.e p) p.2
def Vrow (p : Pair) := varV c.b.B (c.o p) (c.e p) p.2
def UVrow (k : Fin 3 ⊕ Fin 3) (p : Pair) := pairComp
    (varU c.b.B c.b.K (c.o p) (c.e p)) (varV c.b.B (c.o p) (c.e p)) k p.2

theorem sUrow : c.Sm c.Urow := by
  have a : c.Sm (dot c.B c.K) := c.sdot c.sB c.sK
  have n : ∀ p ∈ c.U, dot c.B c.K p ≠ 0 := fun _ hp => ne_of_gt hp.1.2.2
  exact ((c.sd.div a n).smul c.sK).sub c.sD

theorem sVrow : c.Sm c.Vrow := by
  have a : c.Sm (fun p => fderiv ℝ c.b.B p.2) :=
    (c.hw.setting.field_smooth.fderiv_of_isOpen c.hw.setting.isOpen (by simp)).comp
      contDiffOn_snd fun _ hp => hp.1.2
  exact ((a.clm_apply c.sD).sub (contDiffOn_cross c.se c.sB)).congr fun _ _ =>
    varV_eq _ _ _ _

theorem sUVrow (k : Fin 3 ⊕ Fin 3) : c.Sm (c.UVrow k) := by
  cases k with
  | inl i => exact c.scoord c.sUrow i
  | inr i => exact c.scoord c.sVrow i

theorem cJets (n : ℕ) : ContinuousOn (Function.uncurry (c.b.jets n)) c.U := by
  unfold Function.uncurry jets jetNorm
  refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
    continuousOn_finsetSum _ fun k _ => ContinuousOn.abs ?_
  refine (c.scarts (c.sUVrow k) (List.ofFn l)).continuousOn.congr fun p hp => ?_
  exact (c.frozen_carts (c.sUVrow k) (List.ofFn l) hp).symm

theorem mass_bound :
    ∃ V : Set E3, IsOpen V ∧ c.b.Γ ⊆ V ∧ ∃ A : ℝ, ∀ z ∈ V, c.b.mass z ≤ A := by
  have h := PrimitiveRank.isCompact_core c.b.fill
  obtain ⟨P,Q,a,b,i,j,r⟩ := generalized_tube_lemma h h c.op c.inc
  have m := c.hw.restrict ((a.inter b).inter c.hw.open_fit)
    (subset_inter (subset_inter i j) c.hw.around) inter_subset_right
  obtain ⟨V,T,v,t,l,s,g⟩ := m.orbit_compact
  have inc : T ×ˢ T ⊆ c.U := fun _ hp => r ⟨(l hp.1).1.1,(l hp.2).1.2⟩
  obtain ⟨C,u⟩ := (t.prod t).exists_bound_of_continuousOn ((c.cJets 16).mono inc)
  refine ⟨V,v.open_fit,v.around,Real.sqrt (period*C^2),fun z hz => Real.sqrt_le_sqrt ?_⟩
  have d := v.continuous_jet hz 16
  have e := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) period_pos.le
    ((d.pow 2).intervalIntegrable _ _) (continuous_const (y := C^2) |>.intervalIntegrable _ _)
    (fun v _ => by
      have y := u (z,c.b.Φ v z) ⟨s hz,g z hz v⟩
      rw [Function.uncurry_apply_pair, ← jetOrbit] at y
      simpa only [Real.norm_eq_abs,sq_abs,Pi.pow_apply] using! pow_le_pow_left₀ (norm_nonneg _) y 2)
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at e
  exact e

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Derive the shear transport cost from a fitted estimate. The fit is fixed at z, and the two
higher derivatives coincide with derivatives of K. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

variable (c : Frame)

variable {g : Scalar}

def Cost (z : ℕ → E3) (g : Scalar) : Prop :=
  ∀ m : ℕ, m ≤ 3 → (fun j => ‖iteratedFDeriv ℝ m
    (c.b.K - fit c.b.K (z j)) (c.p j)‖) =O[atTop] g

theorem cost {z : ℕ → E3} (h : c.Cost z g) : c.JetCost g := by
  have a : c.test c.loss =O[atTop] g := by
    let R := fun i => c.dk (c.p i) - crossLeftCLM (fitAxis c.b.K (z i))
    have y : R =O[atTop] g := by
      apply IsBigO.trans _ (h 1 (by decide))
      refine IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _),norm_iteratedFDeriv_one,c.b.diff_fit _ (c.sub (c.mem i))]
      exact le_rfl
    refine (IsBigO.trans (IsBigO.of_bound ‖projSkew‖ ?_) y)
    filter_upwards with i
    have u := projSkew.le_opNorm (R i)
    unfold R at u
    rw [map_sub,proj_axis,sub_zero] at u
    exact u
  have d : c.test (fderiv ℝ c.dk) =O[atTop] g := by
    apply IsBigO.trans _ (h 2 (by decide))
    refine IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _),c.b.norm_two_fit _ (c.sub (c.mem i))]
    exact le_rfl
  refine ⟨⟨c.sLoss,a,?_⟩,⟨c.sdk.fderiv_of_isOpen c.op (by simp),d,?_⟩⟩
  · rw [loss,c.test_eq (c.d_post projSkew c.sdk c.L)]
    exact c.post_bound projSkew (c.apply_bound d c.sL)
  · refine c.apply_bound (a := fderiv ℝ (fderiv ℝ c.dk)) ?_ c.sL
    apply IsBigO.trans _ (h 3 (by decide))
    refine IsBigO.of_bound' (Eventually.of_forall fun i => ?_)
    have he : EqOn (fderiv ℝ (c.b.K - fit c.b.K (z i)))
        (fun y => c.dk y - crossLeftCLM (fitAxis c.b.K (z i))) c.patch :=
      fun _ hy => c.b.diff_fit _ (c.sub hy)
    have he' : fderiv ℝ (fderiv ℝ (c.b.K - fit c.b.K (z i))) =ᶠ[𝓝 (c.p i)] fderiv ℝ c.dk := by
      filter_upwards [c.op.mem_nhds (c.mem i)] with y hy
      rw [(he.eventuallyEq_of_mem (c.op.mem_nhds hy)).fderiv_eq,fderiv_sub_const]
    rw [Real.norm_of_nonneg (norm_nonneg _),← norm_iteratedFDeriv_fderiv (n := 2),
      ← norm_iteratedFDeriv_fderiv (n := 1),norm_iteratedFDeriv_one,he'.fderiv_eq]
    exact le_rfl
end

end QS.CoreZero.Frame
end

/-! Spatial variation of the angular term in the pressure equation.
The two smooth multiples of NΨ and LΨ are differentiated before
specializing to a critical orbit. -/

@[expose] public section

namespace QS.CoreZero

open Set Filter Asymptotics Background
open scoped ContDiff

noncomputable section

def spin (b : Background) (w : Coeff) (x : E3) := w.Ω x (b.K x)

/-- The angular coefficient needed for the drift estimates. -/
def SpinRow (b : Background) (W : Set E3) (w : Coeff) :=
  ContDiffOn ℝ ∞ w.A W ∧ ∃ P Q : E3 → ℂ, ContDiffOn ℝ ∞ P W ∧ ContDiffOn ℝ ∞ Q W ∧
    ∀ x ∈ W, spin b w x - w.A x * shear b.B x =
      P x * ↑(fderiv ℝ b.Ψ x (normal b.B x)) + Q x * ↑(fderiv ℝ b.Ψ x (binormal b.B x))

namespace Frame

variable {c : Frame} {g : Scalar} {w : Coeff} {a f : E3 → ℂ}

theorem d_product (c : Frame) (X : VF) (ha : c.Smooth a) (hf : c.Smooth f)
    {x} (hx : x ∈ c.patch) :
    D X (a*f) x = a x * D X f x + D X a x * f x := by
  unfold D
  rw [fderiv_mul (c.df ha hx) (c.df hf hx),add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]
  ring

theorem Band.cleft (h : c.Band g f) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Band g (a*f) := by
  rw [mul_comm]
  exact (h.post (ContinuousLinearMap.mul ℝ ℂ)).eval hs ha

theorem Low.cleft (h : c.Low g f) (hs : c.s =O[atTop] g) (ha : c.Smooth a) :
    c.Low g (a*f) :=
  ⟨h.toBand.cleft hs ha,fun X hx => (((h.step X hx).cleft hs ha).add
    (h.toBand.cleft hs (c.dir ha hx))).congr fun _ hy => (c.d_product X ha h.smooth hy).symm⟩

theorem Low.cplx {r : RF} (h : c.Low g r) : c.Low g (Complex.ofRealCLM ∘ r) :=
  ⟨h.toBand.post _,fun X hx => ((h.step X hx).post _).congr (c.d_post _ h.smooth X).symm⟩

theorem Measured.shear (h : c.Measured g) : c.Band g (CoreZero.shear c.b.B) :=
  (h.R.post Complex.ofRealCLM).add ((h.I.post Complex.ofRealCLM).cleft h.grow
    (contDiffOn_const (c := Complex.I)))

theorem Measured.spin (h : c.Measured g) (e : SpinRow c.b c.W w) :
    c.Low g (CoreZero.spin c.b w - w.A * CoreZero.shear c.b.B) := by
  obtain ⟨_,P,Q,hp,hq,eq⟩ := e
  exact ((h.flux.u.cplx.cleft h.grow (hp.mono inter_subset_left)).add
    (h.flux.v.cplx.cleft h.grow (hq.mono inter_subset_left))).congr fun x hx => (eq x hx.1).symm

def spinError (c : Frame) (w : Coeff) (X : VF) :=
  D X (CoreZero.spin c.b w) - w.A * D X (CoreZero.shear c.b.B)

theorem Measured.spinError (h : c.Measured g) (e : SpinRow c.b c.W w)
    {X : VF} (s : c.Smooth X) : c.Band g (c.spinError w X) := by
  have k := h.spin e
  have u : c.Smooth w.A := e.1.mono inter_subset_left
  have a : c.Smooth (CoreZero.spin c.b w) := by
    have t := k.smooth.add (u.mul h.shear.smooth)
    simp only [Pi.sub_apply,Pi.mul_apply,sub_add_cancel] at t
    exact t
  refine ((k.step X s).add (h.shear.cleft h.grow (c.dir u s))).congr ?_
  intro x hx
  erw [Pi.add_apply,c.d_diff _ a (u.mul h.shear.smooth) _ hx,Pi.sub_apply,
    c.d_product _ u h.shear.smooth hx]
  simp only [Frame.spinError,Pi.mul_apply,Pi.sub_apply]
  ring

theorem Measured.recover (c : Frame) (v : Amplitudes) (s : c.s =O[atTop] g)
    (n : (c.experiment v).y (c.experiment v).N =O[atTop] g)
    (l : (c.experiment v).z =O[atTop] g) : c.Measured g := by
  have a := c.trace_bounds v
  have b : (c.experiment v).minus =O[atTop] g := Scale.sub n (Scale.imag l)
  have k := Scale.sub b (a.first.trans s)
  rw [sub_sub_cancel] at k
  exact c.measured v s n l ((Scale.unscale a.unit).trans k)

def fixedL (c : Frame) (X : VF) (f : E3 → ℂ) (x : E3) :=
  fderiv ℝ (fun y => fderiv ℝ f y (X x)) x (c.L x)

theorem fixedL_eq (c : Frame) (X : VF) (hf : c.Smooth f) {x} (hx : x ∈ c.patch) :
    c.fixedL X f x = fderiv ℝ (fderiv ℝ f) x (c.L x) (X x) := by
  unfold fixedL
  rw [fderiv_clm_apply (c.df (hf.fderiv_of_isOpen c.op (by simp)) hx)
    (differentiableAt_const (X x))]
  simp

theorem Measured.second (h : c.Measured g) (e : SpinRow c.b c.W w)
    {X : VF} (s : c.Smooth X) (d : c.test (D X (CoreZero.shear c.b.B)) =O[atTop] g) :
    (c.test (c.fixedL X (CoreZero.spin c.b w)) -
      c.test w.A * c.test (c.fixedL X (CoreZero.shear c.b.B))) =O[atTop] g := by
  have u : c.Smooth w.A := e.1.mono inter_subset_left
  have a : c.Smooth (CoreZero.spin c.b w) := by
    have t := (h.spin e).smooth.add (u.mul h.shear.smooth)
    simp only [Pi.sub_apply,Pi.mul_apply,sub_add_cancel] at t
    exact t
  have k : c.test (c.spinError w (D c.L X)) =O[atTop] c.s := (h.spinError e (c.dir s c.sL)).size
  have z := Scale.left (c.bound (c.dir u c.sL)) d
  refine (((h.spinError e s).diff.sub (k.trans h.grow)).add z).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards with j
  let x := c.p j
  have hx : x ∈ c.patch := c.mem j
  change D c.L (c.spinError w X) x - c.spinError w (D c.L X) x +
    D c.L w.A x * D X (CoreZero.shear c.b.B) x =
      c.fixedL X (CoreZero.spin c.b w) x - w.A x * c.fixedL X (CoreZero.shear c.b.B) x
  rw [c.fixedL_eq X a hx,c.fixedL_eq X h.shear.smooth hx]
  unfold Frame.spinError
  erw [c.d_diff _ (c.dir a s) (u.mul (c.dir h.shear.smooth s)) _ hx,
    Pi.sub_apply,Pi.sub_apply,Pi.mul_apply,c.d_product _ u (c.dir h.shear.smooth s) hx,
    c.d_D _ s a hx,c.d_D _ s h.shear.smooth hx]
  ring

theorem drift_bound (c : Frame) (e : SpinRow c.b c.W w) (v : Amplitudes) :
    (c.experiment {v with Ω := fun _ => w.Ω}).Drift c.s (w.A ∘ c.p) := by
  let u : Amplitudes := {v with Ω := fun _ => w.Ω}
  constructor
  · rintro _ (rfl|rfl)
    · exact (c.measured_one.spinError e c.sN).size
    · exact (c.measured_one.spinError e c.sL).size
  · intro g s n l
    have h := Measured.recover c u s n l
    rintro _ (rfl|rfl)
    · exact h.second e c.sN n
    · exact h.second e c.sL l

end Frame

end

end QS.CoreZero
end

/-! From a bound at arbitrary phases to angular derivatives of the shear in the physical units. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open Asymptotics

def MoveCost (z : ℕ → E3) (d : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ j in atTop, ∀ v ∈ Icc 0 period, ∀ n : ℕ, n ≤ 3 →
    ‖iteratedFDeriv ℝ n (b.K - fit b.K (z j)) (b.Φ v (z j))‖ ≤ C * (d j)^2

def shearRate (z : E3) (v : ℝ) := D b.K (shear b.B) (b.Φ v z)

variable {b} {W : Set E3} {z : ℕ → E3} {d t : ℕ → ℝ} {C : ℝ}

theorem Departing.mass_bound (h : b.Departing W z) (hw : b.Ready W) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ j in atTop, b.mass (z j) ≤ A := by
  let c : Cylinder.Patch := ⟨b,W,hw⟩
  obtain ⟨V,op,s,A,u⟩ := c.mass_bound
  refine ⟨max A 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),?_⟩
  filter_upwards [(h.crit (fun _ => 0) (fun _ => ⟨le_rfl,period_pos.le⟩)).close V op s] with j hj
  change b.Φ 0 (z j) ∈ V at hj
  rw [b.core.extended.action.zero _ (hw.within (h.base j)).1] at hj
  exact (u _ hj).trans (le_max_left _ _)

theorem Departing.vanish (h : b.Departing W z) (hw : b.Ready W) (hs : b.SmallFit W)
    (ht : Phases t) : Tendsto (fun j => b.modulus (z j) (t j)) atTop (𝓝 0) := by
  have a := h.crit t ht
  have k : Tendsto (fun j => size b.Ψ (b.atPhase z t j)) atTop (𝓝 0) := by
    intro V hv
    refine a.near (P := fun x => size b.Ψ x ∈ V) ?_
    intro x hx
    exact (cont_size (b := b) (b.fill.axis.1 hx)) (by rwa [flat_size b _ hx])
  obtain ⟨A,_,bound⟩ := a.modulus_bound hw hs
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun j => A * size b.Ψ (b.atPhase z t j)) atTop (𝓝 0) by
      simpa using k.const_mul A) (Eventually.of_forall fun _ => norm_nonneg _) bound

theorem Departing.move (h : b.Departing W z) (hw : b.Ready W)
    (l : ∀ᶠ j in atTop, d j ≤ 1) (p : ∀ᶠ j in atTop, 0 ≤ d j)
    (a : 0 < C) (k : ∀ᶠ j in atTop, b.M 14 (z j) ≤ C * b.mass (z j) * d j^4) :
    b.MoveCost z d := by
  obtain ⟨A,ha,hr⟩ := h.recover hw
  obtain ⟨B,hb,hb'⟩ := h.mass_bound hw
  refine ⟨A*C*B,?_⟩
  filter_upwards [l,p,k,hr,hb'] with j hj pj kj rj bj v _ n hn
  have b' := (h.active j).le
  calc
    _ ≤ A * b.M 14 (z j) := rj v n (by omega)
    _ ≤ A * (C * B * d j ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ ha.le
      exact kj.trans (mul_le_mul (mul_le_mul_of_nonneg_left bj a.le)
        (pow_le_pow_of_le_one pj hj (by decide : 2 ≤ 4)) (by positivity) (by positivity))
    _ = _ := by ring

theorem MoveCost.rate (m : b.MoveCost z d) (hw : b.Ready W) (hs : b.SmallFit W)
    (hz : b.Departing W z) (ht : Phases t) :
    (fun j => b.shearRate (z j) (t j)) =O[atTop] (fun j => (↑(d j ^ 2) : ℂ)) ∧
    (fun j => D (binormal b.B) (D b.K (shear b.B)) (b.atPhase z t j)) =O[atTop]
      (fun j => (↑(d j ^ 2) : ℂ)) := by
  let c : Frame := ⟨b,W,hw,hs,b.atPhase z t,hz.crit t ht⟩
  have a : c.Cost z (fun j => (↑(d j ^ 2) : ℂ)) := by
    intro n hn
    obtain ⟨C,h⟩ := m
    refine IsBigO.of_bound C ?_
    filter_upwards [h] with j hj
    rw [Real.norm_of_nonneg (norm_nonneg _),Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact hj _ (ht j) _ hn
  have k := (c.cost a).spinBound
  exact ⟨k.val,k.diff⟩

theorem Gain.move (h : b.Gain z d C) (hw : b.Ready W) (hs : b.SmallFit W)
    (hz : b.Departing W z) : b.MoveCost z d := by
  obtain ⟨A,ha,q⟩ := hz.mass_bound hw
  have n := hz.vanish hw hs (t := fun _ => 0) (fun _ => ⟨le_rfl,period_pos.le⟩)
  have l : ∀ᶠ j in atTop, d j ≤ 1 := by
    have k : Tendsto (fun j => C*b.modulus (z j) 0) atTop (𝓝 0) := by simpa using n.const_mul C
    filter_upwards [k.eventually (gt_mem_nhds zero_lt_one)] with j hj
    exact (h.compare j 0 ⟨le_rfl,period_pos.le⟩).1.trans hj.le
  refine ⟨C*A,?_⟩
  filter_upwards [l,q] with j hj qj v hv k hk
  have p := h.pos
  exact (h.rigid j v hv k (by omega)).trans
    ((mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (h.nz j).le hj (by decide : 2 ≤ 4)) p.le)
      qj (h.active j).le (by positivity)).trans_eq (by ring))

theorem Gain.covariance (h : b.Gain z d C) (hw : b.Ready W) (hs : b.SmallFit W)
    (hz : b.Departing W z) (ht : Phases t) (v : Amplitudes) :
    let r := b.trial (b.atPhase z t) v
    r.T =O[atTop] (r.a * r.a) ∧ r.T' =O[atTop] (r.a * r.a) := by
  intro r
  have a : (fun j => (↑(d j ^ 2) : ℂ)) =O[atTop] (r.a * r.a) := by
    simpa only [Complex.ofReal_mul,sq,Pi.mul_def] using! Scale.mul (h.delta ht v) (h.delta ht v)
  have k := (h.move hw hs hz).rate hw hs hz ht
  exact ⟨k.1.trans a,k.2.trans a⟩

end

end QS.CoreZero.Background
end

/-! The maximum shear suffices in the three estimates. Its oscillation is quadratically small and its
nonvanishing follows from the last gain. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)

open Asymptotics

/-- Gain estimates at the three indices used, together with harmonic
dominance at degree sixteen. The second inequality is undivided. -/
def HighModes (W : Set E3) : Prop :=
  ∀ z, b.Departing W z → ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop,
    b.mass (z j) ≤ C * b.mode (z j) ∧
    ∀ v ∈ Icc 0 period, IsMaxOn (b.modulus (z j)) (Icc 0 period) v →
      ∀ k : ℕ, 14 ≤ k → k ≤ 16 →
        b.M k (z j) ≤ C * b.M (k+1) (z j) * b.modulus (z j) v ^ 2

variable {b} {W : Set E3} {z : ℕ → E3} {d t : ℕ → ℝ} {w : Coeff}

theorem Departing.rate_cont (h : b.Departing W z) (hw : b.Ready W)
    (e : b.Expansion W w) (j : ℕ) :
    ContinuousOn (fun v => ‖b.shearRate (z j) v‖) (Icc 0 period) := by
  intro v hv
  have a := b.core.extended.action.continuous_orbit (hw.within (h.base j)).1
  have u := h.point j hv
  have q := ((e.local_eq _ (h.base j) _ u).shear.fderiv_right (m := 1) (by simp)).continuousAt
  have g := (hw.setting.generator_smooth.continuousOn.continuousAt
    (hw.setting.isOpen.mem_nhds (hw.within u)))
  exact ((q.clm_apply g).comp (f := fun y => b.Φ y (z j)) (x := v)
    a.continuousAt).norm.continuousWithinAt

theorem MoveCost.uniform (m : b.MoveCost z d) (hw : b.Ready W) (hs : b.SmallFit W)
    (e : b.Expansion W w) (hz : b.Departing W z) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ j in atTop, ∀ v ∈ Icc 0 period, ‖b.shearRate (z j) v‖ ≤ C * d j^2 := by
  choose t ht top using fun j => isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr period_pos.le) (hz.rate_cont hw e j)
  obtain ⟨C,hc,k⟩ := (m.rate hw hs hz ht).1.exists_pos
  refine ⟨C,hc,?_⟩
  filter_upwards [k.bound] with j hj v hv
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hj
  exact (top j hv).trans hj

theorem MoveCost.compare (m : b.MoveCost z d) (hw : b.Ready W) (hs : b.SmallFit W)
    (e : b.Expansion W w) (hz : b.Departing W z) (ht : Phases t)
    (a : ∀ j, d j = b.modulus (z j) (t j)) :
    ∀ᶠ j in atTop, ∀ v ∈ Icc 0 period, d j ≤ 2 * b.modulus (z j) v := by
  obtain ⟨C,hc,k⟩ := m.uniform hw hs e hz
  have n : Tendsto d atTop (𝓝 0) := by rw [funext a]; exact hz.vanish hw hs ht
  have r : Tendsto (fun j => (C*period)*d j) atTop (𝓝 0) := by simpa using n.const_mul (C*period)
  filter_upwards [k,r.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with j hj q v hv
  have u := b.core.extended.action
  let f := fun x => shear b.B (b.Φ x (z j))
  have p (x) (hx : x ∈ Icc 0 period) : HasDerivWithinAt f (b.shearRate (z j) x) (Icc 0 period) x := by
    have y := (e.local_eq _ (hz.base j) _ (hz.point j hx)).shear.differentiableAt (by simp)
    have r := y.hasFDerivAt.comp_hasDerivAt x (u.velocity (z j) (hw.within (hz.base j)).1 x)
    exact r.hasDerivWithinAt
  have l := (convex_Icc (0:ℝ) period).norm_image_sub_le_of_norm_hasDerivWithin_le p hj hv (ht j)
  have bnd : ‖t j - v‖ ≤ period := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [(ht j).1,(ht j).2,hv.1,hv.2]
  have g : 0 ≤ d j := (a j).symm ▸ norm_nonneg _
  have u' := l.trans (mul_le_mul_of_nonneg_left bnd (by positivity))
  have ll : d j - b.modulus (z j) v ≤ C * d j ^ 2 * period := by
    conv_lhs => rw [a j]
    exact (norm_sub_norm_le _ _).trans u'
  nlinarith only [ll,mul_le_mul_of_nonneg_right q.le g]

theorem HighModes.modal (h : b.HighModes W) (hw : b.Ready W) (hs : b.SmallFit W)
    (e : b.Expansion W w) : b.Modal W := by
  intro z hz v hv
  choose t ht max using fun j => isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr period_pos.le) (hz.cont hw e j).1
  let d := fun j => b.modulus (z j) (t j)
  have dn (j) : 0 ≤ d j := norm_nonneg _
  obtain ⟨C,hc,k⟩ := h z hz
  have high : ∀ᶠ j in atTop, 0 < d j ∧ b.M 15 (z j) ≤ C*b.mass (z j)*d j^2 ∧
      b.M 14 (z j) ≤ C^2*b.mass (z j)*d j^4 := by
    filter_upwards [k] with j hj
    have a := hj.2 _ (ht j) (max j)
    have low : b.M 15 (z j) ≤ C*b.mass (z j)*d j^2 := a 15 (by decide) (by decide)
    refine ⟨?_,low,?_⟩
    · refine (dn j).lt_of_ne ?_
      intro he
      have last : b.mass (z j) ≤ C * b.M 17 (z j) * d j^2 := a 16 (by decide) le_rfl
      rw [← he,zero_pow (by decide : 2 ≠ 0),mul_zero] at last
      exact (hz.active j).not_ge last
    calc
      _ ≤ C*b.M 15 (z j)*d j^2 := a 14 le_rfl (by decide)
      _ ≤ C*(C*b.mass (z j)*d j^2)*d j^2 := by gcongr
      _ = _ := by ring
  have m := hz.move hw ((hz.vanish hw hs ht).eventually (gt_mem_nhds zero_lt_one)
    |>.mono fun _ hj => hj.le) (Eventually.of_forall dn) (pow_pos hc 2)
    (high.mono fun _ hj => hj.2.2)
  let L := 16*C^2+4*C
  have s : 16*C^2 ≤ L := le_add_of_nonneg_right (by positivity)
  have r : 4*C ≤ L := le_add_of_nonneg_left (by positivity)
  refine ⟨L,by unfold L; positivity,?_⟩
  filter_upwards [k,high,m.compare hw hs e hz ht (fun _ => rfl)] with j hj hq a
  let u := b.modulus (z j) (v j)
  have p : d j ≤ 2*u := a _ (hv j)
  have n : 0 < u := by linarith [hq.1]
  have b' := (hz.active j).le
  have y := dn j
  refine ⟨n,?_,?_,hj.1.trans (mul_le_mul_of_nonneg_right (by linarith : C ≤ L) (Real.sqrt_nonneg _))⟩
  · calc
      _ ≤ C*b.mass (z j)*d j^2 := hq.2.1
      _ ≤ C*b.mass (z j)*(2*u)^2 := by gcongr
      _ = 4*C*b.mass (z j)*u^2 := by ring
      _ ≤ L*b.mass (z j)*u^2 := by gcongr
  · calc
      _ ≤ C^2*b.mass (z j)*d j^4 := hq.2.2
      _ ≤ C^2*b.mass (z j)*(2*u)^4 := by gcongr
      _ = 16*C^2*b.mass (z j)*u^4 := by ring
      _ ≤ L*b.mass (z j)*u^4 := by gcongr

end

end QS.CoreZero.Background
end
