module

public import QS.Proofs.IndependentClockDimensionFree
public import QS.Lib.IndependentClockDimensionScaleChoice

/-! Any failure of the bound over the norm field yields a pole of the
norm with a moving direction over the joint curvature and clock field. -/

@[expose] public section

namespace QS.IndependentClock

open Pressure ActiveClock ActiveClock.Polar ActiveClock.LogOrder IntermediateField
  LaurentSeries MomentField

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem Chart.ground (h : Chart d J s) (i : ℕ) (hi : i ∈ fixedState)
    (hx : i ≠ 4) (hp : i ≠ 5) (hy : i ≠ 12) (hg : i ≠ 43) :
    polarPoint d s i ∈ base d s := by
  have h1 := h.early 1 1 (by decide) (by unfold TransportPairs.slot; decide)
  have h2 := h.early 2 2 le_rfl (by unfold TransportPairs.slot; decide)
  simp only [fixedState,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact k_mem_base d s
  · change jetVars d s 1 ∈ base d s
    rw [jet_k_inv h.regular h.center]
    exact inv_mem (k_mem_base d s)
  · exact jet_const _ d s 2 (by decide)
  · exact jet_const _ d s 3 (by decide)
  · exact (hx rfl).elim
  · exact (hp rfl).elim
  · exact (hy rfl).elim
  · exact h1.1
  · exact h1.2
  · exact h2.1
  · exact h2.2
  · exact jet_const _ d s 25 (by decide)
  · exact jet_const _ d s 26 (by decide)
  · exact jet_const _ d s 27 (by decide)
  · exact jet_const _ d s 28 (by decide)
  · exact jet_const _ d s 29 (by decide)
  · exact jet_const _ d s 30 (by decide)
  · exact jet_const _ d s 35 (by decide)
  · exact jet_const _ d s 36 (by decide)
  · exact jet_const _ d s 37 (by decide)
  · exact (hg rfl).elim

def NormPole (d : PressureData) (s : ℝ) (o : ℂ⸨X⸩ → ℚ) :=
  Slice.Moving (reals (base d s)) o (Slice.norm (polarPoint d s))
    (Slice.entries (polarPoint d s))

theorem Chart.norm_pole (h : Chart d J s) (hn : ¬NormBound d s) :
    ∃ o, NormPole d s o := by
  let y := polarPoint d s
  let B := reals (base d s)
  have hc : taylorAt d.Gc s = Slice.norm y := Gc_eq h.regular h.center
  have hl : Extension B (Slice.norm y) ≤ reals (normField d s) :=
    adjoin_le_iff.mpr (Set.insert_subset (by rw [← hc]; exact norm_mem d s)
      (show B ≤ reals (normField d s) from base_le_norm d s))
  unfold NormBound at hn
  obtain ⟨hg,hn⟩ := not_imp.mp hn
  have ht : Transcendental B (Slice.norm y) := by rw [← hc]; exact hg
  by_cases hx : IsAlgebraic (normField d s) (taylorAt d.x s)
  · have hp : Transcendental (Extension B (Slice.norm y)) (y 5) :=
      fun ha => hn ⟨hx,show IsAlgebraic (reals (normField d s)) (y 5) from algebraic_mono hl ha⟩
    obtain ⟨o,ho⟩ := Slice.generic ht (hp.pow (by decide : 0 < 2))
      [y 4^2,y 12^2,y 40^2,y 41^2,y 42]
    exact ⟨o,ho.congr (fun _ => (List.Perm.swap _ _ _).mem_iff)⟩
  have hx' : Transcendental (Extension B (Slice.norm y)) (y 4) :=
    fun ha => hx (show IsAlgebraic (reals (normField d s)) (y 4) from algebraic_mono hl ha)
  exact Slice.generic ht (hx'.pow (by decide : 0 < 2)) [y 5^2,y 12^2,y 40^2,y 41^2,y 42]

end QS.IndependentClock
