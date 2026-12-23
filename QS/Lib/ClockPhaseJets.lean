module

public import QS.Lib.ClockPhaseLimits
import QS.Lib.MomentFieldPowerCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! On rational functions D preserves regularity at a nonzero finite
point. This gives limits of all jets, including a zero rising factor. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
open PressurePlace.Face

theorem rat_zpow (ht : t ∈ rational u) (l : ℤ) : t^l ∈ rational u := by
  obtain ⟨n,rfl|rfl⟩ := Int.eq_nat_or_neg l
  · rw [zpow_natCast]; exact pow_mem ht _
  rw [zpow_neg,zpow_natCast]; exact inv_mem (pow_mem ht _)

theorem rat_iter (hf : f ∈ rational u) (i : ℕ) :
    (derivative ℂ)^[i] f ∈ rational u := by
  induction i with
  | zero => exact hf
  | succ i ih => rw [Function.iterate_succ_apply']; exact rational_D ih

theorem scaled_step (ha : At u v a) (ht : t ∈ rational u) (hn : t ≠ 0)
    (hs : v.small t) (hd : Near v (derivative ℂ t) (-d)) (hf : f ∈ rational u)
    {l : ℤ} (hb : Near v (t^l*f) b) :
    Near v (t^(l+1)*derivative ℂ f) ((l:ℂ)*d*b) := by
  have hh := Near.zero.mpr (hs.mul (ha.Dreg (mul_mem (rat_zpow ht l) hf) hb.reg))
  have hl : Near v (l:Ser) (l:ℂ) := by simpa only [map_intCast] using Near.const v l
  have he := hh.sub ((hl.mul hd).mul hb)
  have hz : derivative ℂ (t^l) = l*t^l/t * derivative ℂ t :=
    ParticularConic.constants.deriv.zpow hn _
  convert he using 1
  · rw [derivative_mul,hz,zpow_add₀ hn,zpow_one]
    field_simp
    ring
  · ring

theorem jets (ha : At u v a) (ht : t ∈ rational u) (hn : t ≠ 0)
    (hs : v.small t) (hd : Near v (derivative ℂ t) (-d)) (hf : f ∈ rational u)
    {l : ℤ} (hb : Near v (t^l*f) b) (i : ℕ) :
    Near v (t^(l+(i:ℤ))*(derivative ℂ)^[i] f) (rise d (l*d) b i) := by
  induction i with
  | zero => simpa [rise] using hb
  | succ i ih =>
    rw [Function.iterate_succ_apply',rise,Nat.cast_succ,← add_assoc]
    convert scaled_step ha ht hn hs hd (rat_iter hf i) ih using 1
    push_cast
    ring

end
end QS.ClockCurve.Curve.PhaseTest
