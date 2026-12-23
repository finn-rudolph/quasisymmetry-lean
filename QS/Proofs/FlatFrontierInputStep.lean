module

public import QS.Proofs.FlatFrontierKernelStep
import QS.Proofs.FlatFrontierRowElim
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The observation equations at arbitrary nonzero frequency. Exact powers of the slope norm,
including the first derivative. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip

noncomputable def powU (n : ℤ) (i : ℕ) := modeRoot n ^ max 5 (i+4)
noncomputable def powV (r : ℝ) (n : ℤ) (i : ℕ) := modeMu r n ^ (i+2)

theorem power_T (r : ℝ) {n : ℤ} (hn : n ≠ 0) (i : ℕ) :
    powV r n (i+1) * (freq n ^ 2 * (direction r).2) = powV r n i := by
  rw [powV,powV,show i+1+2 = i+2+1 by omega,pow_succ,mul_assoc,mul_comm (modeMu _ _),
    freq_mu r hn,mul_one]

theorem power_L (r : ℝ) {n : ℤ} (hn : n ≠ 0) (i : ℕ) :
    powV r n (i+1) * (freq n ^ (count i + 1) * ((direction r).2:ℂ) ^ (i+2)) =
      powU n i * slopeNorm r := by
  let l := modeRoot n
  let b := (slopeNorm r : ℂ)
  have hl : l ≠ 0 := root_ne hn
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (slopeNorm_pos r).ne'
  have ht : modeMu r n = b * l^2 := by rw [modeMu,← sq_root]
  have hu : ((direction r).2:ℂ) = b⁻¹ := by simp [direction,b]
  rw [powV,powU,ht,hu,mul_pow,← pow_mul,show freq n = l⁻¹ from rfl,inv_pow,inv_pow]
  rw [show 2*(i+1+2) = max 5 (i+4) + (count i+1) by unfold count; omega,pow_add l (max 5 (i+4))]
  change b^(i+1+2) * (l ^ max 5 (i+4) * l ^ (count i+1)) *
    ((l^(count i+1))⁻¹ * (b^(i+2))⁻¹) = l ^ max 5 (i+4) * b
  rw [show i+1+2 = i+2+1 by omega,pow_succ b]
  field_simp

namespace Input

variable (I : Input) (R : Kernel) (d : FlatCollar) (θ γ : Plane → ℝ)

theorem step (r : ℝ) {n : ℤ} (hn : n ≠ 0) (i : ℕ) (y : Plane) :
    let b := I.B R d θ γ i
    let z := (param r n,y)
    powV r n (i+1) • I.B R d θ γ (i+1) z =
      powV r n i • ((modeMu r n * pole d θ γ z) • b z +
        (meriv d b z + composeRow (b z) (I.N z))) +
        (powU n i * slopeNorm r) • composeRow (R.row d false i (freq n,y)) (I.L z) := by
  have hm : powV r n (i+1) = powV r n i * modeMu r n := by
    rw [powV,powV,show i+1+2 = i+2+1 by omega,pow_succ]
  dsimp only
  rw [B_succ]
  simp only [param,smul_add,smul_smul,← mul_assoc (powV r n i) (modeMu r n),← hm,
    power_T r hn,power_L r hn]

end Input
end QS.FrontierRows
