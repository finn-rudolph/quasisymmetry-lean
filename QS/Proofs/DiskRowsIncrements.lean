module

public import QS.Proofs.DiskRowsDelta
public import QS.Proofs.DiskRowsModes
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! All terminal increments, on the abstract open set of regularity. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ} {l : ℝ}

theorem osc_a (h : d.RegularOn J) (hl : l ∈ J) (j i : ℕ)
    (hj : j ≤ 4) (hi : TransportPairs.slot j i) :
    HasDerivAt (d.modes.a j i) (-(i:ℝ) * d.profiles.n * d.modes.b j i l) l := by
  have h0 := h.modes j i hj hi
  rw [← (h0.2.2 l hl).1]
  exact (h0.1.differentiableOn (by simp) l hl |>.differentiableAt
    (h.isOpen.mem_nhds hl)).hasDerivAt

theorem increments (h : d.RegularOn J) : HasIncrementsOn d J := by
  constructor
  · exact fun _ hm h5 _ hi l _ => direct_terminal d hm h5 hi l
  · exact fun _ hm _ l hl => pivot hm (h.positive l hl) h.transverse
  · intro l hl
    dsimp only
    obtain ⟨r0,r1⟩ := rho2 d
    have hd := (osc_a h hl 1 1 (by decide) (by unfold TransportPairs.slot; decide)).neg
    rw [deltaQ_eq h (by decide) (by decide) hl, r0, r1, hd.deriv]
    simp; ring
  · intro l hl
    dsimp only
    obtain ⟨r0,r1,r2⟩ := rho3 d
    have hd := (osc_a h hl 2 2 (by decide) (by unfold TransportPairs.slot; decide)).const_mul (-4)
    have he : deriv (rho d 3 1) l = (-4:ℝ) * (-((2:ℕ):ℝ) * d.profiles.n * d.modes.b 2 2 l) := by
      rw [r1]; exact hd.deriv
    rw [deltaQ_eq h (by decide) (by decide) hl, deltaC_eq d (by decide) (by decide)
      (by decide) (by decide), he, r0, r1, r2]
    norm_num; constructor <;> ring
  · intro l hl
    dsimp only
    obtain ⟨r0,r1,r2,r3⟩ := rho4 d
    have hd := (osc_a h hl 3 1 (by decide) (by unfold TransportPairs.slot; decide)).neg.sub
      ((osc_a h hl 3 3 (by decide) (by unfold TransportPairs.slot; decide)).const_mul 9)
    have he : deriv (rho d 4 1) l =
        -(-((1:ℕ):ℝ) * d.profiles.n * d.modes.b 3 1 l) -
        9 * (-((3:ℕ):ℝ) * d.profiles.n * d.modes.b 3 3 l) := by
      rw [r1]; exact hd.deriv
    rw [deltaQ_eq h (by decide) (by decide) hl, deltaC_eq d (by decide) (by decide)
      (by decide) (by decide), deltaC_eq d (by decide) (by decide) (by decide) (by decide),
      he, r0, r1, r2, r3]
    norm_num; (repeat' apply And.intro) <;> ring
  · intro l hl
    dsimp only
    obtain ⟨r0,r1,r2,r3,r4⟩ := rho5 d
    have hd := ((osc_a h hl 4 2 (by decide) (by unfold TransportPairs.slot; decide)).const_mul
      (-4)).sub ((osc_a h hl 4 4 (by decide) (by unfold TransportPairs.slot; decide)).const_mul 16)
    have he : deriv (rho d 5 1) l =
        -4 * (-((2:ℕ):ℝ) * d.profiles.n * d.modes.b 4 2 l) -
        16 * (-((4:ℕ):ℝ) * d.profiles.n * d.modes.b 4 4 l) := by
      rw [r1]; exact hd.deriv
    rw [deltaQ_eq h (by decide) (by decide) hl, deltaC_eq d (by decide) (by decide)
      (by decide) (by decide), deltaC_eq d (by decide) (by decide) (by decide) (by decide),
      deltaC_eq d (by decide) (by decide) (by decide) (by decide), he, r0, r1, r2, r3, r4]
    norm_num; (repeat' apply And.intro) <;> ring

end

end QS.DiskRows
