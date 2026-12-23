module

public import QS.Lib.ActiveClockFieldState

/-! A common finite differential field extension for the active modes. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries IntermediateField

/-- A finite list of algebraic elements over a differential field generates
a finite field already closed under differentiation. The finiteness hypothesis
on the list is only used for finite dimensionality. -/
theorem stable_adjoin {F K : Type*} [Field F] [Field K] [Algebra F K] [CharZero F]
    {D : K → K} (hD : IsDerivative D) {A : IntermediateField F K}
    (ha : ∀ y ∈ A, D y ∈ A) {S : Set K} [Finite S] (hs : ∀ y ∈ S, IsAlgebraic A y) :
    FiniteDimensional A (adjoin A S) ∧ ∀ y ∈ adjoin A S, D y ∈ adjoin A S := by
  refine ⟨finiteDimensional_adjoin fun y hy => (hs y hy).isIntegral, ?_⟩
  have hle : A ≤ (adjoin A S).restrictScalars F :=
    fun y hy => (adjoin A S).algebraMap_mem ⟨y, hy⟩
  have hcl : adjoin A S ≤ algebraicClosure A K :=
    adjoin_le_iff.mpr (fun y hy => mem_algebraicClosure_iff.mpr (hs y hy))
  exact fun y hy => hD.algebraic_mem (A := A) (E := (adjoin A S).restrictScalars F)
    hle (fun z hz => hle (ha z hz)) hy (mem_algebraicClosure_iff.mp (hcl hy))

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {r : ℕ}

theorem curvatureClock_algebraic (hk : IsAlgebraic (d.clockField s) (taylorAt d.k s)) :
    ∀ y ∈ d.curvatureClockField s, IsAlgebraic (d.clockField s) y := by
  apply algebraic_adjoin_le
  rintro y (rfl | ⟨a, rfl⟩)
  · exact algebraic_of_mem (clock_mem d s)
  · exact mem_algebraicClosure_iff.mp
      (series_mem (E := (algebraicClosure (d.clockField s) ℂ⸨X⸩).restrictScalars ℂ)
        (laurentD.closure_mem (clock_D_mem d s)) (mem_algebraicClosure_iff.mpr hk) a)

theorem shifted_mem (hr : d.RegularOn J) (hs : s ∈ J) {E : IntermediateField ℂ ℂ⸨X⸩}
    (hd : ∀ y ∈ E, derivative ℂ y ∈ E) (hk : taylorAt d.k s ∈ E)
    (hu : taylorAt d.σ s ∈ E) (ht : taylorAt d.τ s ∈ E) :
    taylorAt d.x s ∈ E ∧ taylorAt d.pD s ∈ E ∧ taylorAt d.Yc s ∈ E := by
  have hx : taylorAt d.x s ∈ E := by
    rw [x_eq]
    exact E.mul_mem (E.neg_mem (C_mem E _)) hu
  rw [pD_eq hr hs, Yc_eq hr hs]
  exact ⟨hx, E.add_mem (E.div_mem (hd _ hk) hk) hx, E.add_mem (E.sub_mem ht (C_mem E _))
    (E.div_mem (C_mem E _) (pow_mem hk _))⟩

/-- Neither activity nor an equation beyond Riccati is needed for the
finite-field implication once tilt is algebraic. -/
theorem finite_clock_state (hr : d.RegularOn J) (hc : d.CompatibleOn J)
    (hs : s ∈ J) (hr4 : r ≤ 4) (h : TaylorRowsThrough d s r)
    (hu : IsAlgebraic (d.curvatureClockField s) (taylorAt d.σ s))
    (hk : IsAlgebraic (d.clockField s) (taylorAt d.k s)) :
    d.FiniteClockStateAt s r := by
  let S := ({taylorAt d.k s, taylorAt d.σ s, taylorAt d.τ s} : Set ℂ⸨X⸩)
  let E := adjoin (d.clockField s) S
  have halg : ∀ y ∈ S, IsAlgebraic (d.clockField s) y := by
    rintro _ (rfl | rfl | h')
    · exact hk
    · exact algebraic_descend (curvatureClock_algebraic hk) hu
    · rw [Set.mem_singleton_iff.mp h']
      exact algebraic_descend (curvatureClock_algebraic hk) (tau_algebraic hr hs h hu)
  obtain ⟨hfin, hd⟩ := stable_adjoin laurentD (clock_D_mem d s) halg
  refine ⟨hfin, ?_⟩
  have hm : ∀ {f : ℝ → ℝ}, taylorAt f s ∈ E → ∀ a, derivativeSeries f s a ∈ E :=
    fun {_} => series_mem (E := E.restrictScalars ℂ) hd
  have hkE : taylorAt d.k s ∈ E := subset_adjoin _ S (by simp [S])
  have huE : taylorAt d.σ s ∈ E := subset_adjoin _ S (by simp [S])
  have htE : taylorAt d.τ s ∈ E := subset_adjoin _ S (by simp [S])
  obtain ⟨hx, hp, hy⟩ := shifted_mem hr hs (E := E.restrictScalars ℂ) hd hkE huE htE
  intro a
  refine ⟨hm hkE a, hm huE a, hm htE a, hm hx a, hm hp a, hm hy a, ?_⟩
  intro j m hj hslot
  obtain ⟨ha, hb⟩ := modes_mem hr hc hs (hj.trans hr4) hslot
  have le : d.clockField s ≤ E.restrictScalars ℂ :=
    fun y hy => E.algebraMap_mem ⟨y, hy⟩
  exact ⟨hm (le ha) a, hm (le hb) a⟩

end QS.ActiveClock
