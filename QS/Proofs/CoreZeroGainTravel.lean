module

public import QS.Proofs.CoreZeroFitMeans
public import QS.Proofs.CoreZeroFitTilt
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Ring

/-! A version of the cylindrical clock and circuit for an arbitrary
normalization. The argument for the angular mean follows `CoreZeroFitMeans` with the peak and
failed power estimate removed. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch

open scoped ContDiff
open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

variable (c : Patch)

structure Travel where
  x : E3
  onCore : x ∈ c.b.Γ
  z : ℕ → E3
  conv : Tendsto z atTop (𝓝 x)
  scale : ℕ → ℝ

namespace Travel

variable {c} (a : c.Travel)

def track : Track c.basis :=
  ⟨points c.b a.z,Motion.inside c.inc a.onCore a.conv,a.scale⟩

theorem near : Near a.track c.b := ⟨c.inc,pairs_tendsto a.onCore a.conv⟩

theorem fade : c.m.Fades a.track :=
  ⟨fun i j k => a.near.raw_small c.m.su _ _ _ (c.flat.u i j k),
   fun i j k => a.near.raw_small c.m.sw _ _ _ (c.flat.w i j k),
   fun i j k => a.near.raw_small c.m.sh _ _ _ (c.flat.h i j k)⟩

theorem height : c.m.Height a.track := by
  obtain ⟨Z,s,z,e⟩ := c.vertical
  exact ⟨Z,s,fun i j k => a.near.raw_small s _ _ _ (z i j k),e⟩

structure Sized (n : ℕ) : Prop where
  u : a.track.Sized c.m.u n
  w : a.track.Sized c.m.w n
  h : a.track.Sized c.m.h n

theorem circuit (s : a.Sized 9) : c.m.Circuit a.track 9 := by
  have u := a.conv.eventually (c.b.fill.equilibrium.isOpen.mem_nhds (c.b.fill.axis.1 a.onCore))
  have A := c.b.core.extended.action
  refine ⟨by decide,⟨4,rfl⟩,s.u,s.w,s.h,a.fade.u,a.fade.w,a.fade.h,?_,?_⟩
  · filter_upwards [u,whole_period.mp a.track.mem] with i hi hq
    constructor
    · change (a.z i,c.b.Φ (2*Real.pi) (a.z i)) = (a.z i,c.b.Φ 0 (a.z i))
      rw [A.period hi,A.zero _ hi]
    · intro t ht
      rw [c.generator (hq t ht)]
      exact (hasDerivAt_const t (a.z i)).prodMk (A.velocity _ hi t)
  · filter_upwards [u,whole_period.mp a.track.mem] with i hi hq
    have e : a.track.point (i,0) = (a.z i,a.z i) := Prod.ext rfl (A.zero _ hi)
    rw [e]
    exact c.chart.fitted _ (e ▸ hq 0 times_left)

theorem tick_small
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

theorem clock (y : a.Sized 9) : MeanFree (a.track.J c.m.h 0 0 0) := by
  let P : Signal := fun v => a.track.scale v.1 * c.pointer (a.z v.1) v.2
  let R : Signal := fun v => a.track.scale v.1 *
    (inner ℝ (c.test (a.z v.1) v.2) (delta c.b (a.track.point v)) / c.b.r^2)
  have us := y.u 0 0 0 (by decide)
  have ws := y.w 0 0 0 (by decide)
  have hs := y.h 0 0 0 (by decide)
  have sx := (a.tick_small c.sX 0 (fun _ _ => by rw [c.DX,mul_zero])).mul us
  have sy := (a.tick_small c.sY 0 (fun _ _ => by rw [c.DY,mul_zero])).mul ws
  have sd := (a.tick_small c.sD 1 (fun _ hp => by rw [c.DD,c.core_N hp,mul_one])).mul hs
  have e : Small (R - a.track.out c.m.h 0 0 0) := by
    apply ((sx.add sy).add sd).congr
    filter_upwards [a.track.mem] with v hv
    let y := a.track.point v
    let z := a.z v.1
    let t := v.2
    let s := a.track.scale v.1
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
  change MeanFree (shadow (a.track.out c.m.h 0 0 0))
  rw [← he]
  apply mean_of_signal (f := P) b
  filter_upwards [a.conv.eventually (c.hw.open_fit.mem_nhds (c.hw.around a.onCore))] with i hi
  exact ⟨by simp [P,c.pointer_loop hi],fun t _ => (c.pointer_deriv hi t).const_mul (a.track.scale i)⟩

end Travel

end
end QS.CoreZero.Cylinder.Patch
