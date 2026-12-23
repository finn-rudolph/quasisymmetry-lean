module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import QS.Proofs.CoreZeroJetZero
public import QS.Proofs.CoreZeroKernelDomain
public import QS.Proofs.CoreZeroVanishing
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import QS.Lib.FrenetCross
import QS.Lib.ParametricIntegral
import QS.Lib.PeriodicMean
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import QS.Proofs.NonzeroJoinGeometry
import QS.Proofs.PropagateFlow

/-! The periodic angular primitive pairs the fitted displacement against a uniformly rotating test
vector. Only its value on the limiting orbit is used. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


theorem onIntervals {z : ℕ → E3} {x : E3} (l : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun v : Index => (z v.1,v.2)) sweep (𝓝ˢ ({x} ×ˢ times)) := by
  intro V hV
  obtain ⟨O,o,i,s⟩ := mem_nhdsSet_iff_exists.mp hV
  obtain ⟨A,B,hA,_,a,b,j⟩ := generalized_tube_lemma isCompact_singleton
    (show IsCompact times from isCompact_Icc) o i
  apply whole_period.mpr
  filter_upwards [l.eventually (hA.mem_nhds (a (mem_singleton _)))] with n hn t ht
  exact s (j (show (z n,t) ∈ A ×ˢ B from ⟨hn,b ht⟩))

namespace Patch

variable (c : Patch)

def test (z : E3) (t : ℝ) := rotatePoint 0 (fitAxis c.b.K z) t (c.b.K z)

theorem stest {x : E3} (hx : x ∈ c.b.Γ) (t : ℝ) :
    ContinuousAt (Function.uncurry c.test) (x,t) := by
  have h : ContinuousAt (fun p : E3 × ℝ => (p.1,p.1,p.2/period)) (x,t) :=
    continuousAt_fst.prodMk_nhds (continuousAt_fst.prodMk_nhds (continuousAt_snd.div_const _))
  have a := c.hw.smooth_test.continuousOn.continuousAt
    ((domain_open c.hw.open_fit).mem_nhds
      (show (x,x,t/period) ∈ domain c.W from ⟨c.hw.around hx,c.hw.around hx,trivial⟩))
  simpa only [Function.comp_def,extend,testVec,div_mul_cancel₀ _ period_pos.ne'] using!
    a.comp (f := fun p : E3 × ℝ => (p.1,p.1,p.2/period)) (x := (x,t)) h

theorem core_test {x : E3} (hx : x ∈ c.b.Γ) (t : ℝ) :
    c.test x t = c.D (x,c.b.Φ t x) := by
  have a := test_on_core c.hw hx hx (t/period)
  rw [testVec,path,div_mul_cancel₀ _ period_pos.ne'] at a
  have h : (x,c.b.Φ t x) ∈ corePairs c.b := ⟨hx,c.b.core.orbit x hx ▸ mem_range_self t⟩
  unfold test
  rw [a,D,fit,(c.hw.exact_fit x hx).1,(c.hw.exact_fit x hx).2]
  exact sub_eq_zero.mp (DFunLike.congr_fun (c.b.flat _ h.2 0) 0)

theorem core_N {p : Pair} (hp : p ∈ corePairs c.b) : c.N p = c.b.r^2 := by
  have h := hp.2
  obtain ⟨u,_,circle⟩ := c.b.circle
  rw [circle] at h
  rw [c.radius,ρ,D,fit,(c.hw.exact_fit _ hp.1).1,(c.hw.exact_fit _ hp.1).2,
    rotationField,norm_cross_sq_eq,u,real_inner_comm (p.2-c.b.o),h.1,h.2]
  ring

def tick (v : Spatial) (p : E3 × ℝ) :=
  inner ℝ (c.test p.1 p.2) (v (sample c.b p)) / c.b.r^2

theorem tick_small {M n : ℕ} (a : c.m.Challenge c.b M n)
    {v : Spatial} (s : c.Sm v) (r : ℝ)
    (e : ∀ p ∈ corePairs c.b, inner ℝ (c.D p) (v p) = c.b.r^2 * r) :
    Small (fun u => c.tick v (a.z u.1,u.2) - r) := by
  have g : Tendsto (fun p => c.tick v p - r) (𝓝ˢ ({a.x} ×ˢ times)) (𝓝 0) := by
    intro V hV
    apply eventually_nhdsSet_iff_forall.mpr
    rintro ⟨x,t⟩ ⟨hx,_⟩
    obtain rfl : x = a.x := hx
    have h : sample c.b (a.x,t) ∈ corePairs c.b :=
      ⟨a.onCore,c.b.core.orbit _ a.onCore ▸ mem_range_self t⟩
    have y : ContinuousAt (sample c.b) (a.x,t) :=
      continuousAt_fst.prodMk_nhds
        ((c.b.core.extended.action.contDiffAt_uncurry c.b.fill.equilibrium.isOpen
          (c.b.fill.axis.1 a.onCore) t).continuousAt.comp
          (f := Prod.swap) (x := (a.x,t)) continuous_swap.continuousAt)
    have w : ContinuousAt (fun p => c.tick v p - r) (a.x,t) :=
      (((c.stest a.onCore t).inner ((s.continuousOn.continuousAt
        (c.op.mem_nhds (c.inc h))).comp y)).div_const _).sub continuousAt_const
    have hr := c.b.circle.2.1
    have eq : c.tick v (a.x,t) - r = 0 := by
      change inner ℝ (c.test a.x t) (v (sample c.b (a.x,t))) / c.b.r^2 - r = 0
      rw [c.core_test a.onCore t,show c.D (a.x,c.b.Φ t a.x) = c.D (sample c.b (a.x,t)) from rfl,
        e _ h,mul_div_cancel_left₀ _ (pow_ne_zero 2 hr.ne'),sub_self]
    exact w (show V ∈ 𝓝 (c.tick v (a.x,t) - r) by rwa [eq])
  exact g.comp (onIntervals a.conv)

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Zero angular mean, including orbits with zero departure. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch)

def pointer (z : E3) (t : ℝ) :=
  inner ℝ (c.test z t) (c.b.Φ t z - fitOrigin c.b.K z) / c.b.r^2

theorem pointer_deriv {z : E3} (hz : z ∈ c.W) (t : ℝ) :
    HasDerivAt (c.pointer z) (inner ℝ (c.test z t) (delta c.b (z,c.b.Φ t z)) / c.b.r^2) t := by
  have d : HasDerivAt (c.test z) (cross (fitAxis c.b.K z) (c.test z t)) t := by
    simpa only [rotationField,sub_zero] using!
      hasDerivAt_rotatePoint (o := 0) (c.hw.fit _ hz).unit (c.b.K z) t
  have p := (c.b.core.extended.action.velocity z (c.hw.within hz).1 t).sub_const (fitOrigin c.b.K z)
  refine ((d.inner ℝ p).div_const (c.b.r^2)).congr_deriv ?_
  rw [real_inner_comm _ (cross _ _),inner_cross_skew]
  simp only [delta,fit,rotationField,inner_sub_right]
  ring

theorem pointer_loop {z : E3} (hz : z ∈ c.W) : c.pointer z period = c.pointer z 0 := by
  have hu := (c.hw.within hz).1
  rw [pointer,pointer,c.b.core.extended.action.zero _ hu,period,c.b.core.extended.action.period hu,
    test,test,NonzeroJoin.rotatePoint_two_pi,rotatePoint_zero]

theorem clock : c.chart.Clock := by
  intro M n a
  let a' : c.m.Challenge c.b M n := a
  let P : Signal := fun v => a'.track.scale v.1 * c.pointer (a'.z v.1) v.2
  let R : Signal := fun v => a'.track.scale v.1 *
    (inner ℝ (c.test (a'.z v.1) v.2) (delta c.b (a'.track.point v)) / c.b.r^2)
  have us := a'.sized (f := c.m.u) (.inl rfl) 0 0 0 (by unfold wt; omega)
  have ws := a'.sized (f := c.m.w) (.inr (.inl rfl)) 0 0 0 (by unfold wt; omega)
  have hs := a'.sized (f := c.m.h) (.inr (.inr rfl)) 0 0 0 (by unfold wt; omega)
  have sx := (c.tick_small a' c.sX 0 (fun _ _ => by rw [c.DX,mul_zero])).mul us
  have sy := (c.tick_small a' c.sY 0 (fun _ _ => by rw [c.DY,mul_zero])).mul ws
  have sd := (c.tick_small a' c.sD 1 (fun _ hp => by rw [c.DD,c.core_N hp,mul_one])).mul hs
  have e : Small (R - a'.track.out c.m.h 0 0 0) := by
    apply ((sx.add sy).add sd).congr
    filter_upwards [a'.track.mem] with v hv
    let y := a'.track.point v
    let z := a'.z v.1
    let t := v.2
    let s := a'.track.scale v.1
    change (inner ℝ (c.test z t) (c.X y) / c.b.r^2 - 0) * (s * c.m.u y) +
      (inner ℝ (c.test z t) (c.Y y) / c.b.r^2 - 0) * (s * c.m.w y) +
      (inner ℝ (c.test z t) (c.D y) / c.b.r^2 - 1) * (s * c.m.h y) =
      s * (inner ℝ (c.test z t) (delta c.b y) / c.b.r^2) - s * c.m.h y
    rw [c.departure hv,inner_add_right,inner_add_right,real_inner_smul_right,
      real_inner_smul_right,real_inner_smul_right]
    ring
  have b := e.bound.add hs
  rw [sub_add_cancel] at b
  have he := e.shadow_zero
  rw [map_sub,sub_eq_zero] at he
  change MeanFree (shadow (a'.track.out c.m.h 0 0 0))
  rw [← he]
  apply mean_of_signal (f := P) b
  filter_upwards [a'.conv.eventually (c.hw.open_fit.mem_nhds (c.hw.around a'.onCore))] with i hi
  exact ⟨by simp [P,c.pointer_loop hi],fun t _ => (c.pointer_deriv hi t).const_mul (a'.track.scale i)⟩

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Vanishing spatial jets persist under smooth pullback and under integration in a parameter. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S U : Set E3} {f : E3 → E} {n : ℕ}

theorem van_of_jet (op : IsOpen U) (inc : S ⊆ U) (s : ContDiffOn ℝ ∞ f U)
    (h : ∀ x ∈ S, ∀ i : ℕ, iteratedFDeriv ℝ i f x = 0) (n : ℕ) : Van S n f := by
  induction n generalizing E with
  | zero =>
    intro x hx
    have e := congrArg (fun z => ‖z‖) (h x hx 0)
    simpa using e
  | succ n ih =>
    refine ⟨fun x hx => ?_,fun v => ?_⟩
    · have e := congrArg (fun z => ‖z‖) (h x hx 0)
      simpa using e
    have d : ContDiffOn ℝ ∞ (fderiv ℝ f) U := s.fderiv_of_isOpen op (by simp)
    have e : Van S n (fderiv ℝ f) := ih d (fun x hx i => by
      apply norm_eq_zero.mp
      rw [norm_iteratedFDeriv_fderiv,h x hx (i+1),norm_zero])
    exact Van.left op inc d (contDiffOn_const (c := v)) e

theorem van_pull {u : E3 → E3} (op : IsOpen U) (inc : S ⊆ U) (s : ContDiffOn ℝ ∞ f U)
    (su : ContDiffOn ℝ ∞ u U) (stay : MapsTo u U U) (pres : MapsTo u S S)
    (h : Van S n f) : Van S n (f ∘ u) := by
  induction n generalizing E with
  | zero => exact fun _ hx => h.value _ (pres hx)
  | succ n ih =>
    have d : ContDiffOn ℝ ∞ (fderiv ℝ f) U := s.fderiv_of_isOpen op (by simp)
    have hg : Van S n (fderiv ℝ f ∘ u) := ih d (h.grad op inc s)
    refine ⟨fun _ hx => h.value _ (pres hx),fun v => ?_⟩
    apply (Van.left op inc (d.comp su stay) (smooth_part op su v) hg).congr op inc
    intro x hx
    unfold partD
    rw [fderiv_comp x (dif op s (stay hx)) (dif op su hx)]
    rfl

theorem van_pds {f : E3 → ℝ} (l : List (Fin 3)) (h : ∀ n, Van S n f) :
    ∀ n, Van S n (pds l f) := by
  induction l with
  | nil => exact h
  | cons i l ih =>
    intro n
    exact (ih (n+1)).2 (EuclideanSpace.single i 1)

theorem van_average {a : E3 × ℝ → ℝ} (op : IsOpen U) (inc : S ⊆ U)
    (s : ContDiffOn ℝ ∞ a (U ×ˢ univ)) (h : ∀ t, Van S n (fun x => a (x,t))) :
    Van S n (fun x => ∫ t in (0:ℝ)..1, a (x,t)) := by
  induction n generalizing a with
  | zero =>
    intro x hx
    exact (intervalIntegral.integral_congr (f := fun t => a (x,t)) (g := fun _ => (0:ℝ))
      (fun t _ => (h t).value x hx)).trans (by simp)
  | succ n ih =>
    refine ⟨fun x hx => ?_,fun v => ?_⟩
    · exact (intervalIntegral.integral_congr (f := fun t => a (x,t)) (g := fun _ => (0:ℝ))
        (fun t _ => (h t).value x hx)).trans (by simp)
    have smooth := contDiffOn_paramDeriv op s
    have ev (t : ℝ) : EqOn (partD v (fun x => a (x,t)))
        (fun x => paramDeriv a (x,t) v) U := by
      intro x hx
      have k := (s.contDiffAt ((op.prod isOpen_univ).mem_nhds
        (show (x,t) ∈ U ×ˢ univ from ⟨hx,trivial⟩))).differentiableAt (by simp)
      have e : HasFDerivAt (fun y => (y,t)) ((ContinuousLinearMap.id ℝ E3).prod 0) x :=
        (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
      exact DFunLike.congr_fun (k.hasFDerivAt.comp x e).fderiv v
    apply (ih (a := fun p => paramDeriv a p v) (smooth.clm_apply contDiffOn_const)
      (fun t => ((h t).2 v).congr op inc (ev t))).congr op inc
    intro x hx
    have hc : Continuous (fun t => paramDeriv a (x,t)) :=
      continuousOn_univ.mp (smooth.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ _ => ⟨hx,trivial⟩)
    rw [partD,(hasFDerivAt_paramIntegral op s hx).fderiv,
      ContinuousLinearMap.intervalIntegral_apply (hc.intervalIntegrable 0 1)]

end

end QS.CoreZero.Cylinder
end

/-! The height fluctuation is the integral of the vertical velocity against linear time. Its
vanishing spatial jets follow by pullback. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch)

def hh (p : Pair) (t : ℝ) := inner ℝ (c.e p) (c.b.path p.2 t)
def hv (p : Pair) (t : ℝ) := period * inner ℝ (c.e p) (c.b.K (c.b.path p.2 t))
def weighted (x : Pair × ℝ) := x.2 * c.hv x.1 x.2
def y (p : Pair) := ∫ t in (0:ℝ)..1, c.weighted (p,t)
def Z := c.y / c.ρ

theorem hh_deriv {p : Pair} (h : p.2 ∈ c.b.U) (t : ℝ) :
    HasDerivAt (c.hh p) (c.hv p t) t := by
  have a := (hasDerivAt_const t (c.e p)).inner ℝ (path_deriv (b := c.b) h t)
  simpa only [inner_zero_left,zero_add,add_zero,real_inner_smul_right] using! a

theorem hv_cont {p : Pair} (h : p.2 ∈ c.b.U) : Continuous (c.hv p) := by
  have a : Continuous (fun t => c.b.K (c.b.path p.2 t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (c.b.core.extended.action.generator_smooth.continuousOn.continuousAt
        (c.b.fill.equilibrium.isOpen.mem_nhds (c.b.core.extended.action.mem h (t*period)))).comp
          (f := c.b.path p.2) (x := t)
          (path_deriv h t).continuousAt
  exact continuous_const.mul (continuous_const.inner a)

theorem y_eq {p : Pair} (h : p.2 ∈ c.b.U) :
    c.y p = inner ℝ (c.e p) p.2 - ∫ t in (0:ℝ)..1, c.hh p t := by
  have der (t : ℝ) : HasDerivAt (fun t => t*c.hh p t) (c.hh p t + t*c.hv p t) t := by
    simpa only [one_mul] using! (hasDerivAt_id' t).mul (c.hh_deriv h t)
  have a : Continuous (c.hh p) :=
    continuous_iff_continuousAt.mpr fun t => (c.hh_deriv h t).continuousAt
  have b : Continuous (fun t => t*c.hv p t) := continuous_id.mul (c.hv_cont h)
  have r := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t ∈ uIcc (0:ℝ) 1) => der t) ((a.add b).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (a.intervalIntegrable _ _) (b.intervalIntegrable _ _),
    zero_mul,sub_zero,one_mul,show c.hh p 1 = inner ℝ (c.e p) p.2 from by
      rw [hh,path_one h],add_comm] at r
  exact eq_sub_of_add_eq r

theorem sw : ContDiffOn ℝ ∞ c.weighted ((c.W ×ˢ c.b.U) ×ˢ univ) := by
  have s : ContDiffOn ℝ ∞ (fun p : Pair × ℝ => c.e p.1) ((c.W ×ˢ c.b.U) ×ˢ univ) :=
    c.hw.axis.comp (contDiff_fst.comp contDiff_fst).contDiffOn fun _ hp => hp.1.1
  have m : ContDiffOn ℝ ∞ (fun p : Pair × ℝ => c.b.path p.1.2 p.2)
      ((c.W ×ˢ c.b.U) ×ˢ univ) :=
    c.b.smooth_path.comp ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      fun _ hp => ⟨hp.1.2,trivial⟩
  exact contDiffOn_snd.mul (contDiffOn_const.mul (s.inner ℝ
    (c.b.core.extended.action.generator_smooth.comp m fun _ hp =>
      c.b.core.extended.action.mem hp.1.2 _)))

theorem sy : c.Sm c.y :=
  (contDiffOn_paramIntegral_infty (c.hw.open_fit.prod c.b.fill.equilibrium.isOpen)
    c.sw).mono fun _ h => ⟨h.1.1,h.1.2.1⟩

theorem sZ : c.Sm c.Z := c.sy.div c.sr fun _ hp => c.rn hp

theorem van_weight (z : E3) (hz : z ∈ c.b.Γ) (t : ℝ) (n : ℕ) :
    Van c.b.Γ n (fun x => c.weighted ((z,x),t)) := by
  have op := c.b.fill.equilibrium.isOpen
  have inc := c.b.fill.axis.1
  have act := c.b.core.extended.action
  let R := rotationField c.b.o c.b.e
  let A := c.b.K - R
  have s : ContDiffOn ℝ ∞ A c.b.U := act.generator_smooth.sub (contDiff_rot _ _).contDiffOn
  have v := van_of_jet op inc s c.b.flat n
  have p := van_pull op inc s (act.contDiffOn_slice (t*period))
    (fun _ h => act.mem h _) (fun y hy => c.b.core.orbit y hy ▸ mem_range_self _) v
  let L : E3 →L[ℝ] ℝ := (t*period) • innerSL ℝ c.b.e
  have q := Van.apply op inc (contDiffOn_const (c := L)) (s.comp (act.contDiffOn_slice (t*period))
    (fun _ h => act.mem h _)) p
  apply q.congr op inc
  intro x _
  simp only [L,smul_apply,innerSL_apply_apply,smul_eq_mul,A,R,Function.comp_apply,Pi.sub_apply,
    inner_sub_right,weighted,hv,e,(c.hw.exact_fit _ hz).1,path,rotationField]
  rw [real_inner_comm (cross _ _),inner_cross_self_left,sub_zero,mul_assoc]

theorem flat_y (l : List (Fin 3)) (p : Pair) (hp : p ∈ corePairs c.b) :
    cartList l c.y p = 0 := by
  have s : ContDiffOn ℝ ∞ (fun v : E3 × ℝ => c.weighted ((p.1,v.1),v.2)) (c.b.U ×ˢ univ) :=
    c.sw.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn fun _ h =>
      ⟨⟨c.hw.around hp.1,h.1⟩,trivial⟩
  have e (n) : Van c.b.Γ n (fun x => c.y (p.1,x)) :=
    van_average c.b.fill.equilibrium.isOpen c.b.fill.axis.1 s (fun t => c.van_weight _ hp.1 t n)
  rw [c.frozen_carts c.sy l (c.inc hp)]
  exact (van_pds l e 0).value _ hp.2

theorem flat_Z : c.Fades c.Z := by
  rw [Z,div_eq_inv_mul]
  exact c.fades_of_gen c.sy (.mul (c.sr.inv (fun _ hp => c.rn hp)) (.seed [])) c.flat_y

end Patch

end

end QS.CoreZero.Cylinder
end

/-! Subtracting the invariant height and dividing by radius gives exactly the angular primitive
required for the radial derivative means. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


namespace Patch

variable (c : Patch) {p : Pair}

theorem y_orbit (h : p ∈ c.U) (r : ℝ) :
    c.y (p.1,c.b.Φ r p.2) =
      inner ℝ (c.e p) (c.b.Φ r p.2) - ∫ t in (0:ℝ)..1, c.hh p t := by
  have hx := h.1.2.1
  have a := c.b.core.extended.action
  have hp : Function.Periodic (c.hh p) 1 := by
    intro t
    unfold hh path
    rw [add_mul,one_mul,period,a.add_period hx]
  have e (t) : c.hh (p.1,c.b.Φ r p.2) t = c.hh p (t + r/period) := by
    simp only [hh,path,e,a.comp_apply hx,add_mul,div_mul_cancel₀ _ period_pos.ne']
  rw [c.y_eq (a.mem hx r)]
  simp_rw [e]
  rw [integral_period_shift hp]
  rfl

theorem y_rate (h : p ∈ c.U) : dir c.m.speed c.y p = inner ℝ (c.e p) (c.K p) := by
  have hx := h.1.2.1
  have a := c.b.core.extended.action
  have he := a.zero p.2 hx
  have v := a.velocity _ hx 0
  rw [he] at v
  have f : HasDerivAt (fun t => (p.1,c.b.Φ t p.2)) (c.m.speed p) 0 := by
    rw [c.generator h]
    exact (hasDerivAt_const (0:ℝ) p.1).prodMk v
  have s := c.df c.sy (show (p.1,c.b.Φ 0 p.2) ∈ c.U from by rwa [he])
  have b := s.hasFDerivAt.comp_hasDerivAt 0 f
  have d := ((hasDerivAt_const (0:ℝ) (c.e p)).inner ℝ v).sub_const
    (∫ t in (0:ℝ)..1, c.hh p t)
  simp only [inner_zero_left,add_zero] at d
  have z := b.unique (d.congr_of_eventuallyEq (Eventually.of_forall (c.y_orbit h)))
  rw [he] at z
  exact z

theorem rho_rate (h : p ∈ c.U) : dir c.m.speed c.ρ p = c.m.u p * c.ρ p := by
  have d := c.DDr h
  have x := c.DXr h
  have y := c.DYr h
  unfold dir at *
  change fderiv ℝ c.ρ p (lift c.D p + c.m.u p • lift c.X p +
    c.m.w p • lift c.Y p + c.m.h p • lift c.D p) = _
  simp only [map_add,map_smul,d,x,y,smul_eq_mul]
  ring

theorem y_rhs (h : p ∈ c.U) : inner ℝ (c.e p) (c.K p) = c.ρ p * c.m.w p := by
  have hd : c.K p - c.D p = _ := c.departure h
  rw [sub_eq_iff_eq_add.mp hd,real_inner_comm]
  simp only [inner_add_left,real_inner_smul_left,c.Xe,c.De,Y,real_inner_self_eq_norm_sq,c.unit h]
  ring

theorem vertical : c.chart.Vertical := by
  refine ⟨c.Z,c.sZ,c.flat_Z.2,?_⟩
  intro p hp
  have h : c.y =ᶠ[𝓝 p] c.ρ * c.Z := by
    filter_upwards [c.op.mem_nhds hp] with v hv
    exact (mul_div_cancel₀ _ (c.rn hv)).symm
  have e : dir c.m.speed c.y p =
      c.ρ p * dir c.m.speed c.Z p + c.Z p * dir c.m.speed c.ρ p := by
    unfold dir
    rw [h.fderiv_eq,fderiv_mul (c.df c.sr hp) (c.df c.sZ hp)]
    simp [smul_eq_mul]
  rw [c.y_rate hp,c.y_rhs hp,c.rho_rate hp] at e
  apply mul_left_cancel₀ (c.rn hp)
  change c.ρ p * c.m.w p = c.ρ p * (dir c.basis.D c.Z p + (dir c.basis.X c.Z p + c.Z p)*c.m.u p +
    dir c.basis.Y c.Z p*c.m.w p + dir c.basis.D c.Z p*c.m.h p)
  rw [e]
  simp only [Motion.speed,dir,map_add,map_smul,smul_eq_mul]
  ring

end Patch

end

end QS.CoreZero.Cylinder
end
