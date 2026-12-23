module

public import QS.Proofs.CoreZeroPhaseCost
public import QS.Proofs.CoreZeroVelocityOrder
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The previous power bound pays for the five additional slots required in the mixed and angular
rows. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section


namespace Motion

variable {q : Basis} {m : Motion q} {b : Background} {M n : ℕ}

def Prior (m : Motion q) (b : Background) (M n : ℕ) :=
  n = 1 ∨ m.Good b (M+6) (n-1)

namespace Challenge

variable (a : m.Challenge b M n)

theorem previous (h : m.Prior b M n) :
    m.SpeedOrder a.track (M+3+2) (a.S ^ (n-1)) := by
  have e (f : Field) (hf : q.Smooth f) (p : f=m.u ∨ f=m.w ∨ f=m.h) :
      a.track.Order f (M+3+2) (a.S ^ (n-1)) := by
    intro i j k le
    rcases h with rfl|⟨C,hc,hd⟩
    · rw [Nat.sub_self,pow_zero]
      exact a.near.raw_bound hf i j k
    have l : q.jet f i j k ∈ m.entries (M+6) :=
      ⟨i,j,k,by omega,p.imp (congrArg (fun u => q.jet u i j k))
        (Or.imp (congrArg (fun u => q.jet u i j k)) (congrArg (fun u => q.jet u i j k)))⟩
    apply IsBigO.of_bound C
    apply whole_period.mpr
    filter_upwards [a.conv.eventually (eventually_nhdsSet_iff_forall.mp hd a.x a.onCore)]
      with r hr t ht
    rw [Pi.pow_apply,Real.norm_of_nonneg (pow_nonneg (a.sn _) _)]
    exact hr t ht _ ⟨_,l,t,ht,rfl⟩
  exact ⟨e _ m.su (.inl rfl),e _ m.sw (.inr (.inl rfl)),e _ m.sh (.inr (.inr rfl))⟩

theorem far {f : Field} (pn : 1 ≤ n) (v : Flat a.track f)
    (p : a.track.Order f (M+3) (a.S^(n-1))) : a.track.Far f a.T M := by
  intro i j k e
  let r := a.track.raw f i j k
  let g : Signal := fun u => a.track.scale u.1 * a.S u
  have l : Small (g * (a.S ^ (n-1))) := by
    have he : g * (a.S ^ (n-1)) = a.power := by
      ext u
      simp only [g,power,Pi.mul_apply,Pi.pow_apply,mul_assoc,← pow_succ',Nat.sub_add_cancel pn]
    rw [he]
    exact a.power_small
  have left : (g*r) =O[sweep] (g * (a.S ^ (n-1))) :=
    (isBigO_refl g sweep).mul (p _ _ _ e)
  have small : Small (g*r) := (isLittleO_one_iff ℝ).mp
    (left.trans_isLittleO ((isLittleO_one_iff ℝ).mpr l))
  apply ((v i j k).add small).congr
  have hp : ∀ᶠ u in sweep, 0 < a.H u.1 := (show Tendsto Prod.fst sweep atTop from tendsto_fst).eventually a.pos
  filter_upwards [hp] with u hu
  change r u + ((a.H u.1)⁻¹ * a.S u) * r u =
    (a.H u.1 + a.S u) * ((a.H u.1)⁻¹ * r u)
  rw [add_mul,← mul_assoc,mul_inv_cancel₀ hu.ne']
  ring

theorem negligible_of {f : Field} (h : a.track.Order f (M+2) (a.S^n))
    {K : ℕ} (l : K ≤ M+2) : negligible a.track f K := by
  intro i j k e
  have r : a.track.out f i j k =O[sweep] a.power := by
    have m := (isBigO_refl (fun u : Index => a.track.scale u.1) sweep).mul (h i j k (by omega))
    simpa only [Pi.pow_apply] using! m
  exact (isLittleO_one_iff ℝ).mp (r.trans_isLittleO ((isLittleO_one_iff ℝ).mpr a.power_small))

end Challenge
end Motion

end

end QS.CoreZero.Cylinder
