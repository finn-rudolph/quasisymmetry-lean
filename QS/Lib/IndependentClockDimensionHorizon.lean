module

public import QS.Lib.IndependentClockDimensionLeading
public import QS.Lib.IndependentClockDimensionLogBase

/-! At infinity of the base parameter the Euler derivative has a
rational logarithmic leading coefficient on every algebraic extension. -/

public section

namespace QS.IndependentClock.AtPole

open ActiveClock ActiveClock.LogOrder IntermediateField MomentField MomentField.Puiseux

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {k : K}
    {D : Derivation ℤ K K} {E : IntermediateField ℝ K}

theorem horizon (ht : Transcendental E k) (hk : D k = k)
    (he : ∀ z ∈ E, D z = 0) (ha : ∀ z : K, IsAlgebraic (Extension E k) z) :
    ∃ o, Horizon D o := by
  obtain ⟨o,ho,hc,hk'⟩ := exists_isOrder_pole ht
  have hbase : ∀ z ∈ E, z ≠ 0 → o z = 0 :=
    fun z hz hn => hc ⟨z,hz⟩ (fun e => hn (congrArg Subtype.val e))
  have hn : k ≠ 0 := fun h => ht (h.symm ▸ algebraic_of_mem (zero_mem _))
  have p : AtInfinity E k o := ⟨ho,hbase,hk',hn⟩
  have hd : IsDerivative D := by
    refine ⟨map_add D, fun a b => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b, add_comm]
  have hr (r : ℝ) := he _ (E.algebraMap_mem r)
  have hu : Euler E ⊤ o D := by
    refine ⟨le_top,⟨fun _ _ => trivial,fun _ _ _ _ => hd.add _ _,
      fun _ _ _ _ => hd.mul _ _, hr⟩,he,?_⟩
    intro z _ hz
    exact chain (c := 0) p (isDerivOn_zero E) (isDerivOn_zero E) hd hr
      (fun t hh => by rw [he t hh, zero_mul, add_zero]) (.zero _) (by rw [hk]; exact .of_eq hk')
      (ha _) hz
  refine ⟨o,ho,?_,fun a h => p.euler_exact hu (by trivial) hk (by trivial) (ha a) h⟩
  intro q hq
  apply hbase _ _ (Rat.cast_ne_zero.mpr hq)
  rw [← map_ratCast (algebraMap ℝ K)]
  exact E.algebraMap_mem _

end QS.IndependentClock.AtPole
