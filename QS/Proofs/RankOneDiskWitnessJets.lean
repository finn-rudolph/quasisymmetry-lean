module

public import QS.Lib.RankGaugeNormal
import QS.Lib.RankDiskReconstructSource
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Low jets in the physical meridian. Both primitives have the form
`w⁴ + v² a`, with `w,v` the displacements in squared radius and height
in one order or the other. Only a few jets of the displacements are needed. -/

@[expose] public section

namespace QS.RankOneDiskWitness

open RankDisk RankDisk.Gauge BoozerDisk Filter Topology
open scoped ContDiff

noncomputable section

variable {f g a u z H : Plane → ℝ}

theorem smul (hf : Smooth f) (hg : Smooth g) : Smooth (fun p => f p * g p) := by
  filter_upwards [hf,hg] with p h k
  exact h.mul k

theorem coeff_eq (he : f =ᶠ[𝓝 0] g) (i j : ℕ) : jet f i j = jet g i j := by
  obtain ⟨W, hW, ho, h0⟩ := mem_nhds_iff.mp he
  exact jet_congr ho h0 (fun _ h => hW h) i j

theorem coeff_add (hf : Smooth f) (hg : Smooth g) (i j : ℕ) :
    jet (fun p => f p + g p) i j = jet f i j + jet g i j := by
  obtain ⟨W, hW, ho, h0⟩ := mem_nhds_iff.mp (hf.and hg)
  exact jet_add ho h0 (fun _ h => (hW h).1.contDiffWithinAt)
    (fun _ h => (hW h).2.contDiffWithinAt) i j

theorem coeff_mul (hf : Smooth f) (hg : Smooth g) (i j : ℕ) :
    jet (fun p => f p * g p) i j =
      ∑ b ∈ Finset.range (i + 1), ∑ c ∈ Finset.range (j + 1), jet f b c * jet g (i-b) (j-c) := by
  obtain ⟨W, hW, ho, h0⟩ := mem_nhds_iff.mp (hf.and hg)
  exact jet_mul ho h0 (fun _ h => (hW h).1.contDiffWithinAt)
    (fun _ h => (hW h).2.contDiffWithinAt) i j

theorem coeff₀ (f : Plane → ℝ) : jet f 0 0 = f 0 := by simp [jet]; rfl

theorem coeffX (hf : Smooth f) : jet f 1 0 = part X f 0 := by
  rw [jet_x,iteratedDeriv_one,along_one hf]
  simp

theorem coeffY (hf : Smooth f) : jet f 0 1 = part Y f 0 := by
  rw [jet_y,iteratedDeriv_one,along_one hf]
  simp

def square (f : Plane → ℝ) (p : Plane) := f p * f p

theorem ssq (hf : Smooth f) : Smooth (square f) := smul hf hf

theorem sq_coeff (hf : Smooth f) (i j : ℕ) :
    jet (square f) i j =
      ∑ b ∈ Finset.range (i + 1), ∑ c ∈ Finset.range (j + 1), jet f b c * jet f (i-b) (j-c) :=
  coeff_mul hf hf i j

theorem H_coeff (hu : Smooth u) (hz : Smooth z) (ha : Smooth a)
    (he : H =ᶠ[𝓝 0] fun p => u p ^ 4 + z p ^ 2 * a p) (i j : ℕ) :
    jet H i j = jet (square (square u)) i j + jet (fun p => square z p * a p) i j := by
  have h : H =ᶠ[𝓝 0] fun p => square (square u) p + square z p * a p := by
    filter_upwards [he] with p hp
    rw [hp]
    unfold square
    ring
  rw [coeff_eq h, coeff_add (ssq (ssq hu)) (smul (ssq hz) ha)]

/-- In the transverse case the whole line y = 0 is in the midplane. -/
theorem vertical_jets (hu : Smooth u) (hz : Smooth z) (ha : Smooth a)
    (hu0 : u 0 = 0) (hux : jet u 1 0 = -2) (huy : jet u 0 1 = 0)
    (hzx : ∀ i, jet z i 0 = 0) (hzy : jet z 0 1 = 1)
    (ha0 : a 0 = 1 / 2) (he : H =ᶠ[𝓝 0] fun p => u p ^ 4 + z p ^ 2 * a p) :
    Gauged H ∧ 2 * jet H 2 0 = 0 ∧ jet H 4 0 = 16 := by
  have h0 : jet u 0 0 = 0 := (coeff₀ _).trans hu0
  have h1 : jet a 0 0 = 1 / 2 := (coeff₀ _).trans ha0
  have h := H_coeff hu hz ha he
  have hj : jet H 1 1 = 0 ∧ jet H 2 0 = 0 ∧ jet H 0 2 = 1 / 2 ∧ jet H 3 0 = 0 ∧
      jet H 2 1 = 0 ∧ jet H 3 1 = 0 ∧ jet H 4 0 = 16 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [h, sq_coeff (ssq hu), coeff_mul (ssq hz) ha, sq_coeff hu, sq_coeff hz,
        Finset.sum_range_succ, h0, h1, hux, huy, hzx, hzy]
  obtain ⟨h11,h20,h02,h30,h21,h31,h40⟩ := hj
  refine ⟨⟨h11, Or.inl ?_⟩, by rw [h20,mul_zero], h40⟩
  norm_num [h20,h02,h30,h21,h31,h40]

/-- In the radial case the squared radius has no pure y term through degree two. -/
theorem radial_jets (hu : Smooth u) (hz : Smooth z) (ha : Smooth a)
    (hu0 : u 0 = 0) (huy : jet u 0 1 = 0) (huyy : jet u 0 2 = 0)
    (hz0 : z 0 = 0) (hzy : jet z 0 1 = 1)
    (hxx : 2 * jet H 2 0 = 1) (he : H =ᶠ[𝓝 0] fun p => z p ^ 4 + u p ^ 2 * a p) :
    Gauged H ∧ 2 * jet H 2 0 = 1 ∧ 2 * jet H 1 2 = 0 ∧ jet H 0 4 = 1 := by
  have h0 : jet u 0 0 = 0 := (coeff₀ _).trans hu0
  have h1 : jet z 0 0 = 0 := (coeff₀ _).trans hz0
  have h := H_coeff hz hu ha he
  have hj : jet H 1 1 = 0 ∧ jet H 0 2 = 0 ∧ jet H 0 3 = 0 ∧ jet H 1 2 = 0 ∧
      jet H 0 4 = 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [h, sq_coeff (ssq hz), coeff_mul (ssq hu) ha, sq_coeff hu, sq_coeff hz,
        Finset.sum_range_succ, h0, h1, huy, huyy, hzy]
  obtain ⟨h11,h02,h03,h12,h04⟩ := hj
  refine ⟨⟨h11, Or.inr ?_⟩, hxx, by rw [h12,mul_zero], h04⟩
  norm_num [hxx,h02,h03,h12,h04]

end
end QS.RankOneDiskWitness
