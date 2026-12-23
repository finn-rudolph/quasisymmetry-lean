module

public import QS.Proofs.TransverseAlgBasePole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The full Q equation before forcing. The linear coefficient in Dp has order zero and is
independent of p,T,X. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
open QS.MomentField.Puiseux
variable {v : QS.MixedArc.Place F} {z : Jet F} {J W : F} {m : ℚ}


def U (z : Jet F) := z.euler z.G
def V₂ (z : Jet F) := z.euler (U z)
def A (z : Jet F) := 4*U z+2*z.K
def gamma (z : Jet F) := 4*V₂ z-2*U z+d z*z.K
def slope (z : Jet F) :=
  8*V₂ z-6*U z+4*z.G-4*(algebraMap ℝ F z.c.I)^2+6*z.K
def lower (z : Jet F) := low z+2*z.r-4*z.T-4*U z*(2*z.r*z.T-z.r^2)
def rest (z : Jet F) :=
  gamma z*z.X^2-slope z*z.p*z.X+4*algebraMap ℝ F z.c.j*z.T*z.X+
  (4*V₂ z-8*U z)*z.p^2+lower z
def divisor (z : Jet F) := A z*z.T+4*z.r*z.G

namespace BasePole

variable (a : BasePole v z J W m)
include a

theorem hj : J^2 = -1 := a.cc.I_sq

theorem mx : z.X ∈ ambient z J := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
theorem mp : z.p ∈ ambient z J := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))

theorem mw : W ∈ ambient z J := by
  rcases a.chart with ⟨e,_⟩|⟨e,_⟩
  · rw [e]; exact a.mp
  rw [e]; exact a.mx

omit a in
theorem sub : curve J z.K ≤ ambient z J := by
  intro c mc
  apply in_closure.mpr
  apply (mem_acl _ _).mp
  refine acl_mono (s := {J,z.K}) (t := {J,z.K,z.X,z.p}) ?_ ((mem_acl _ _).mpr (in_closure.mp mc))
  intro x hx
  simp at hx ⊢
  tauto

theorem mt : z.T ∈ ambient z J := by
  apply closure_sq
  rw [show z.T^2 = z.G - z.p^2 from by rw [Jet.G,add_sub_cancel_left]]
  exact sub_mem (sub a.mg) (pow_mem a.mp _)

theorem mr : z.r ∈ curve J z.K := Tilt.coeffr a.state.toFlow

theorem md : d z ∈ curve J z.K :=
  sub_mem (ofNat_mem _ 2) ((curve J z.K).algebraMap_mem _)

theorem mU : U z ∈ curve J z.K :=
  Tilt.closed a.state.toFlow a.moving a.hj _ a.mg

theorem mV : V₂ z ∈ curve J z.K :=
  Tilt.closed a.state.toFlow a.moving a.hj _ a.mU

theorem mA : A z ∈ curve J z.K :=
  add_mem (mul_mem (ofNat_mem _ 4) a.mU) (mul_mem (ofNat_mem _ 2) inK)

theorem mG : gamma z ∈ curve J z.K :=
  add_mem (sub_mem (mul_mem (ofNat_mem _ 4) a.mV) (mul_mem (ofNat_mem _ 2) a.mU))
    (mul_mem a.md inK)

theorem mS : slope z ∈ curve J z.K := by
  have t := a.mV
  have u := a.mU
  have g := a.mg
  have k := inK (k := z.K) (j := J)
  unfold slope
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
    apply pow_mem | apply ofNat_mem | apply IntermediateField.algebraMap_mem

theorem mrest : rest z ∈ ambient z J := by
  have t := a.mt
  have p := a.mp
  have x := a.mx
  have s := sub a.mS
  have f := sub a.mG
  have r := sub a.mr
  have u := sub a.mU
  have w := sub a.mV
  have g := sub a.mg
  have d₀ := sub a.md
  unfold rest lower low
  dsimp only
  repeat' first | assumption | apply add_mem | apply sub_mem | apply mul_mem |
    apply div_mem | apply pow_mem | apply neg_mem | apply ofNat_mem |
    apply IntermediateField.algebraMap_mem

theorem dg : z.D z.G = U z*(z.p-z.X) := by
  have n : z.p-z.X ≠ 0 := fun e => a.moving (by rw [a.state.dK,e,mul_zero])
  rw [U,Jet.euler,div_mul_cancel₀ _ n]

theorem du : z.D (U z) = V₂ z*(z.p-z.X) := by
  have n : z.p-z.X ≠ 0 := fun e => a.moving (by rw [a.state.dK,e,mul_zero])
  rw [V₂,Jet.euler,div_mul_cancel₀ _ n]

theorem polar : z.T*area z = z.p*U z*(z.p-z.X)/2-z.G*z.D z.p := by
  have g := a.dg
  rw [Jet.G,a.state.der.add,a.state.der.sq,a.state.der.sq] at g
  unfold Jet.G area
  linear_combination z.p/2*g

theorem row : A z*z.D z.p+rest z-4*z.r*area z = 0 := by
  have f := a.state.der
  have e := Tilt.radial a.state
  rw [a.dg,f.mul,a.du,f.sub,a.state.dX] at e
  unfold A rest slope lower gamma
  linear_combination e

theorem solve :
    divisor z*z.D z.p = 2*z.r*z.p*U z*(z.p-z.X)-z.T*rest z := by
  unfold divisor
  linear_combination z.T*a.row + 4*z.r*a.polar

end BasePole

end Boundary

end

end QS.RankTransverse.V
