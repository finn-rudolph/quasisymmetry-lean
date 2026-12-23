module

public import QS.Proofs.CoreZeroChart
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The cylindrical frame for the osculating fit. The magnetic angular pairing stays positive near
all core pairs. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


abbrev Spatial := Pair → E3

def lift (v : Spatial) : Vec := fun p => (0,v p)
def dot (u v : Spatial) : Field := fun p => inner ℝ (u p) (v p)

structure Patch where
  b : Background
  W : Set E3
  hw : b.Ready W

namespace Patch

variable (c : Patch)

def e : Spatial := fun p => fitAxis c.b.K p.1
def o : Spatial := fun p => fitOrigin c.b.K p.1
def D : Spatial := fun p => fit c.b.K p.1 p.2
def X : Spatial := fun p => cross (c.D p) (c.e p)
def ρ : Field := fun p => ‖c.D p‖
def Y : Spatial := fun p => c.ρ p • c.e p
def N := dot c.D c.D
def K : Spatial := fun p => c.b.K p.2
def B : Spatial := fun p => c.b.B p.2
def d := dot c.B c.D
def U := (c.W ×ˢ c.b.region) ∩ c.d ⁻¹' Ioi 0

theorem smoothBase :
    ContDiffOn ℝ ∞ c.D (c.W ×ˢ c.b.region) ∧ ContDiffOn ℝ ∞ c.B (c.W ×ˢ c.b.region) := by
  exact ⟨contDiffOn_cross (c.hw.axis.comp contDiffOn_fst fun _ hp => hp.1)
    (contDiffOn_snd.sub (c.hw.origin.comp contDiffOn_fst fun _ hp => hp.1)),
    c.hw.setting.field_smooth.comp contDiffOn_snd fun _ hp => hp.2⟩

theorem op : IsOpen c.U :=
  (c.smoothBase.2.inner ℝ c.smoothBase.1).continuousOn.isOpen_inter_preimage
    (c.hw.open_fit.prod c.hw.setting.isOpen) isOpen_Ioi

theorem inc : corePairs c.b ⊆ c.U := by
  rintro ⟨z,x⟩ ⟨hz,hx⟩
  have l := c.hw.within (c.hw.around hx)
  refine ⟨⟨c.hw.around hz,l⟩,?_⟩
  have k : c.b.K x = rotationField c.b.o c.b.e x :=
    sub_eq_zero.mp (DFunLike.congr_fun (c.b.flat x hx 0) 0)
  change 0 < inner ℝ (c.b.B x) (fit c.b.K z x)
  rw [fit,(c.hw.exact_fit _ hz).1,(c.hw.exact_fit _ hz).2,← k]
  exact l.2

abbrev Sm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : Pair → E) :=
  ContDiffOn ℝ ∞ v c.U

variable {p : Pair} {u v : Spatial}

theorem unit (hp : p ∈ c.U) : ‖c.e p‖ = 1 := (c.hw.fit _ hp.1.1).unit
theorem dn (hp : p ∈ c.U) : c.d p ≠ 0 := ne_of_gt hp.2
theorem nonzero (hp : p ∈ c.U) : c.D p ≠ 0 := by
  intro h
  exact c.dn hp (by rw [d,dot,h,inner_zero_right])
theorem rn (hp : p ∈ c.U) : c.ρ p ≠ 0 := norm_ne_zero_iff.mpr (c.nonzero hp)
theorem radius (p : Pair) : c.N p = c.ρ p ^ 2 := real_inner_self_eq_norm_sq _
theorem nn (hp : p ∈ c.U) : c.N p ≠ 0 := by rw [c.radius]; exact pow_ne_zero _ (c.rn hp)

theorem se : c.Sm c.e := c.hw.axis.comp contDiffOn_fst fun _ hp => hp.1.1
theorem sD : c.Sm c.D := c.smoothBase.1.mono inter_subset_left
theorem sX : c.Sm c.X := contDiffOn_cross c.sD c.se
theorem sr : c.Sm c.ρ := c.sD.norm ℝ fun _ hp => c.nonzero hp
theorem sY : c.Sm c.Y := c.sr.smul c.se
theorem sK : c.Sm c.K := c.hw.setting.generator_smooth.comp contDiffOn_snd fun _ hp => hp.1.2
theorem sB : c.Sm c.B := c.smoothBase.2.mono inter_subset_left
theorem sdot (su : c.Sm u) (sv : c.Sm v) : c.Sm (dot u v) := su.inner ℝ sv
theorem sN : c.Sm c.N := c.sdot c.sD c.sD
theorem sd : c.Sm c.d := c.sdot c.sB c.sD
theorem sdelta : c.Sm (delta c.b) := c.sK.sub c.sD
theorem slift (su : c.Sm u) : c.Sm (lift u) := contDiffOn_const.prodMk su
theorem df {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Pair → E}
    (h : c.Sm f) (hp : p ∈ c.U) : DifferentiableAt ℝ f p :=
  (h.contDiffAt (c.op.mem_nhds hp)).differentiableAt (by simp)

end Patch

end

end QS.CoreZero.Cylinder
