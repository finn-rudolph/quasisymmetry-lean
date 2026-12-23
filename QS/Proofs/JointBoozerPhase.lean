module

public import QS.Proofs.JointBoozerChange
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-! The primitive phase line (`JointBoozerAtlas`, part 3, `statements/JointBoozerAtlas.md`).

* `phase_unique`: two primitive phases of one chart differ at most by a simultaneous sign.
  If the two phase covectors are independent the strength is a function of two independent
  real phases, hence constant; otherwise Bézout gives `(m, n) = λ (M, N)` with `λ` a unit.
* `phase_change`: an integral unimodular change of angles carries a primitive phase to a
  primitive phase (`(M, -N) ↦ (M, -N) L`), with the waveform translated.
* `phase_local`: in a continuous family with the fixed lattice, the primitive pair at `t₀`
  persists up to sign nearby. Use uniform closeness of the strengths on the compact fundamental
  square. An independent pair at `t` would make the strength at `t` agree at two
  points where the strength at `t₀` differs by the full oscillation. This avoids Fourier
  uniqueness.
* `fixedPhaseLine`: connectedness of the interval. -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff Topology
open Filter

/-! ### Arithmetic of primitive pairs -/

theorem isCoprime_of_coprime {M N : ℤ} (h : Nat.Coprime M.natAbs N.natAbs) : IsCoprime M N :=
  Int.isCoprime_iff_gcd_eq_one.2 h

theorem coprime_of_isCoprime {M N : ℤ} (h : IsCoprime M N) : Nat.Coprime M.natAbs N.natAbs :=
  Int.isCoprime_iff_gcd_eq_one.1 h

/-- Parallel primitive pairs agree up to a simultaneous sign. -/
theorem pair_of_parallel {M N m n : ℤ} (hMN : IsCoprime M N) (hmn : IsCoprime m n)
    (h : M * n = N * m) : (m = M ∧ n = N) ∨ (m = -M ∧ n = -N) := by
  obtain ⟨x, y, hxy⟩ := hMN
  set l := x * m + y * n
  have hm : m = l * M := by simp only [l]; linear_combination (-m) * hxy + (-y) * h
  have hn : n = l * N := by simp only [l]; linear_combination (-n) * hxy + x * h
  obtain ⟨a, c, hac⟩ := hmn
  have hl : l * (a * M + c * N) = 1 := by rw [← hac, hm, hn]; ring
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hl with h1 | h1
  · left; rw [hm, hn, h1]; simp
  · right; rw [hm, hn, h1]; simp

/-- Two independent integral phases take any pair of real values. -/
theorem solve_phases {M N m n : ℤ} (hD : (M : ℝ) * n - N * m ≠ 0) (a c : ℝ) :
    ∃ u : ℝ × ℝ, (M : ℝ) * u.1 - N * u.2 = a ∧ (m : ℝ) * u.1 - n * u.2 = c := by
  refine ⟨((n * a - N * c) / (M * n - N * m), (m * a - M * c) / (M * n - N * m)), ?_, ?_⟩
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]; ring
  · simp only
    rw [mul_div_assoc', mul_div_assoc', ← sub_div, div_eq_iff hD]; ring

/-! ### Primitive phases of one chart -/

section Phase

variable {B : E3 → E3} {X Y : ℝ × ℝ → E3}

theorem HasPrimitivePhase.neg {M N : ℤ} {b : ℝ → ℝ} (h : HasPrimitivePhase B X M N b) :
    HasPrimitivePhase B X (-M) (-N) (fun y => b (-y)) := by
  obtain ⟨hc, hper, ⟨u, v, huv⟩, hB⟩ := h
  refine ⟨by simpa using hc, ?_, ⟨-u, -v, by simpa using huv⟩, fun w => ?_⟩
  · intro y
    show b (-(y + 2 * Real.pi)) = b (-y)
    rw [neg_add, ← sub_eq_add_neg]
    exact hper.sub_eq (-y)
  · rw [hB w]; beta_reduce; congr 1; push_cast; ring

/-- Two primitive phases of the same chart differ at most by a simultaneous sign. -/
theorem phase_unique {M N m n : ℤ} {b b' : ℝ → ℝ} (h : HasPrimitivePhase B X M N b)
    (h' : HasPrimitivePhase B X m n b') : (m = M ∧ n = N) ∨ (m = -M ∧ n = -N) := by
  by_cases hD : (M : ℝ) * n - N * m = 0
  · exact pair_of_parallel (isCoprime_of_coprime h.1) (isCoprime_of_coprime h'.1)
      (by exact_mod_cast sub_eq_zero.1 hD)
  · exfalso
    obtain ⟨a, a', hne⟩ := h.2.2.1
    obtain ⟨u, hu1, hu2⟩ := solve_phases hD a 0
    obtain ⟨u', hu1', hu2'⟩ := solve_phases hD a' 0
    apply hne
    have e1 := h.2.2.2 u
    have e2 := h'.2.2.2 u
    have e3 := h.2.2.2 u'
    have e4 := h'.2.2.2 u'
    rw [hu1] at e1; rw [hu2] at e2; rw [hu1'] at e3; rw [hu2'] at e4
    rw [← e1, ← e3, e2, e4]

/-- An integral unimodular change of angles carries a primitive phase to a primitive phase, with
the pair `(M, N) ↦ (M L₀₀ - N L₁₀, N L₁₁ - M L₀₁)`. -/
theorem phase_change_pair {M N : ℤ} {b : ℝ → ℝ} (h : HasPrimitivePhase B X M N b)
    {L : Matrix (Fin 2) (Fin 2) ℤ} (hL : IsUnit L.det) {d : ℝ × ℝ}
    (hY : ∀ u, Y u = X (changeAngles L d u)) :
    HasPrimitivePhase B Y (M * L 0 0 - N * L 1 0) (N * L 1 1 - M * L 0 1)
      (fun y => b (y + (M * d.1 - N * d.2))) := by
  obtain ⟨hc, hper, ⟨u, v, huv⟩, hB⟩ := h
  set c : ℝ := M * d.1 - N * d.2
  refine ⟨?_, ?_, ⟨u - c, v - c, by simpa using huv⟩, fun w => ?_⟩
  · -- coprimality through the inverse matrix
    apply coprime_of_isCoprime
    obtain ⟨x, y, hxy⟩ := isCoprime_of_coprime hc
    rw [Matrix.det_fin_two] at hL
    rcases Int.isUnit_iff.1 hL with he | he
    · refine ⟨x * L 1 1 + y * L 0 1, x * L 1 0 + y * L 0 0, ?_⟩
      linear_combination (x * M + y * N) * he + hxy
    · refine ⟨-(x * L 1 1 + y * L 0 1), -(x * L 1 0 + y * L 0 0), ?_⟩
      linear_combination (-(x * M + y * N)) * he + hxy
  · intro y
    show b (y + 2 * Real.pi + c) = b (y + c)
    rw [add_right_comm]; exact hper (y + c)
  · rw [hY w, hB]
    beta_reduce
    congr 1
    simp only [changeAngles, c]
    push_cast
    ring

/-- An integral unimodular change of angles carries a primitive phase to a primitive phase. -/
theorem phase_change {M N : ℤ} {b : ℝ → ℝ} (h : HasPrimitivePhase B X M N b)
    {L : Matrix (Fin 2) (Fin 2) ℤ} (hL : IsUnit L.det) {d : ℝ × ℝ}
    (hY : ∀ u, Y u = X (changeAngles L d u)) :
    ∃ (M' N' : ℤ) (b' : ℝ → ℝ), HasPrimitivePhase B Y M' N' b' :=
  ⟨_, _, _, phase_change_pair h hL hY⟩

/-- A pair equal up to sign to a primitive pair of a chart is a primitive pair of it. -/
theorem phase_of_pm {M N m n : ℤ} {b : ℝ → ℝ} (h : HasPrimitivePhase B X m n b)
    (hpm : (M = m ∧ N = n) ∨ (M = -m ∧ N = -n)) : ∃ b', HasPrimitivePhase B X M N b' := by
  rcases hpm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨b, h⟩
  · exact ⟨_, HasPrimitivePhase.neg h⟩

end Phase

/-! ### Local constancy in a continuous family -/

theorem exists_mem_square (u : ℝ × ℝ) : ∃ r ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi),
    SameAngle u.1 r.1 ∧ SameAngle u.2 r.2 := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨(toIcoMod hp 0 u.1, toIcoMod hp 0 u.2), ⟨?_, ?_⟩, ?_, ?_⟩
  · have := toIcoMod_mem_Ico hp 0 u.1
    simp only [zero_add] at this
    exact Set.Ico_subset_Icc_self this
  · have := toIcoMod_mem_Ico hp 0 u.2
    simp only [zero_add] at this
    exact Set.Ico_subset_Icc_self this
  · exact ⟨toIcoDiv hp 0 u.1, by rw [self_sub_toIcoMod, zsmul_eq_mul]⟩
  · exact ⟨toIcoDiv hp 0 u.2, by rw [self_sub_toIcoMod, zsmul_eq_mul]⟩

/-- Persistence of the primitive line near `t₀` in a continuous family with the fixed period
lattice. -/
theorem phase_local {B : E3 → E3} {D : Set ℝ} (hD : IsOpen D) {X : ℝ → ℝ × ℝ → E3}
    (hfib : ∀ t ∈ D, ∀ u v : ℝ × ℝ, SameAngle u.1 v.1 → SameAngle u.2 v.2 → X t u = X t v)
    (hcont : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => ‖B (X p.1 p.2)‖) (D ×ˢ Set.univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) {M N : ℤ} {b : ℝ → ℝ} (h : HasPrimitivePhase B (X t₀) M N b) :
    ∀ᶠ t in 𝓝 t₀, ∀ (m n : ℤ) (b' : ℝ → ℝ), HasPrimitivePhase B (X t) m n b' →
      (m = M ∧ n = N) ∨ (m = -M ∧ n = -N) := by
  set G : ℝ × (ℝ × ℝ) → ℝ := fun p => ‖B (X p.1 p.2)‖
  obtain ⟨a, a', hne⟩ := h.2.2.1
  set ε := |b a - b a'|
  have hε : 0 < ε := abs_pos.2 (sub_ne_zero.2 hne)
  have hK : IsCompact (Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  have hclose : ∀ᶠ t in 𝓝 t₀, ∀ r ∈ Set.Icc 0 (2 * Real.pi) ×ˢ Set.Icc 0 (2 * Real.pi),
      |G (t, r) - G (t₀, r)| < ε / 2 := by
    apply hK.eventually_forall_of_forall_eventually
    intro r _
    have hGc : ContinuousAt G (t₀, r) :=
      hcont.continuousAt (prod_mem_nhds (hD.mem_nhds ht₀) Filter.univ_mem)
    have h1 := Metric.tendsto_nhds.1 hGc.tendsto (ε / 4) (by positivity)
    have hf : ContinuousAt (fun z : ℝ × (ℝ × ℝ) => G (t₀, z.2)) (t₀, r) :=
      hGc.comp_of_eq (f := fun z : ℝ × (ℝ × ℝ) => (t₀, z.2)) (by fun_prop) rfl
    have h2 := Metric.tendsto_nhds.1 hf.tendsto (ε / 4) (by positivity)
    filter_upwards [h1, h2]
    rintro ⟨z1, z2⟩ hz1 hz2
    simp only [Real.dist_eq] at hz1 hz2
    have : |G (z1, z2) - G (t₀, z2)| ≤ |G (z1, z2) - G (t₀, r)| + |G (t₀, z2) - G (t₀, r)| := by
      calc |G (z1, z2) - G (t₀, z2)| = |(G (z1, z2) - G (t₀, r)) - (G (t₀, z2) - G (t₀, r))| := by
            congr 1; ring
        _ ≤ _ := abs_sub _ _
    show |G (z1, z2) - G (t₀, z2)| < ε / 2
    linarith
  filter_upwards [hclose, hD.mem_nhds ht₀] with t ht htD
  intro m n b' h'
  by_cases hD0 : (M : ℝ) * n - N * m = 0
  · exact pair_of_parallel (isCoprime_of_coprime h.1) (isCoprime_of_coprime h'.1)
      (by exact_mod_cast sub_eq_zero.1 hD0)
  · exfalso
    obtain ⟨u, hu1, hu2⟩ := solve_phases hD0 a 0
    obtain ⟨u', hu1', hu2'⟩ := solve_phases hD0 a' 0
    obtain ⟨r, hr, hr1, hr2⟩ := exists_mem_square u
    obtain ⟨r', hr', hr1', hr2'⟩ := exists_mem_square u'
    have g1 : G (t₀, r) = b a := by
      simp only [G]; rw [← hfib t₀ ht₀ u r hr1 hr2, h.2.2.2 u, hu1]
    have g2 : G (t₀, r') = b a' := by
      simp only [G]; rw [← hfib t₀ ht₀ u' r' hr1' hr2', h.2.2.2 u', hu1']
    have g3 : G (t, r) = G (t, r') := by
      simp only [G]
      rw [← hfib t htD u r hr1 hr2, ← hfib t htD u' r' hr1' hr2', h'.2.2.2 u, h'.2.2.2 u', hu2,
        hu2']
    have c1 := ht r hr
    have c2 := ht r' hr'
    rw [g1] at c1; rw [g2] at c2; rw [g3] at c1
    have : ε < ε := by
      calc ε = |b a - b a'| := rfl
        _ = |(G (t, r') - b a') - (G (t, r') - b a)| := by congr 1; ring
        _ ≤ |G (t, r') - b a'| + |G (t, r') - b a| := abs_sub _ _
        _ < ε / 2 + ε / 2 := add_lt_add c2 c1
        _ = ε := by ring
    exact lt_irrefl _ this

/-! ### The fixed phase line -/

theorem continuousOn_strength {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} (hF : FrameHyp V B s) (hX : IsJointFamily V B s D X) :
    ContinuousOn (fun p : ℝ × (ℝ × ℝ) => ‖B (X p.1 p.2)‖) (D ×ˢ Set.univ) := by
  have h1 : ContinuousOn (Function.uncurry X) (D ×ˢ Set.univ) := hX.smooth.continuousOn
  have h2 : Set.MapsTo (Function.uncurry X) (D ×ˢ Set.univ) V := fun p hp =>
    (chart_mem (hX.chart p.1 hp.1) p.2).1
  exact (hF.field.continuousOn.comp h1 h2).norm

theorem family_fibers {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} (hX : IsJointFamily V B s D X) :
    ∀ t ∈ D, ∀ u v : ℝ × ℝ, SameAngle u.1 v.1 → SameAngle u.2 v.2 → X t u = X t v :=
  fun t ht u v h1 h2 => ((hX.chart t ht).fibers u v).2 ⟨h1, h2⟩

/-- Every joint chart of an angular band carries a primitive phase. -/
theorem chart_has_phase {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hband : IsRegularBand V B p s I) (hang : HasAngularLeaves V B s I) {t : ℝ} (ht : t ∈ I)
    {Y : ℝ × ℝ → E3} (hY : IsJointChart (leaf V s t) B s Y) :
    ∃ (M N : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B Y M N b := by
  obtain ⟨Z, M, N, b, hZ, hph⟩ := hang t ht
  obtain ⟨L, hL, d, hYd⟩ := leaf_change (frameHyp_of_band hband)
    (hband.label.compact t ht) hZ hY
  exact phase_change hph hL hYd

/-- Part 3 of `JointBoozerAtlas`. -/
theorem fixedPhaseLine {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (hband : IsRegularBand V B p s I) (hang : HasAngularLeaves V B s I) :
    HasFixedPhaseLine V B s I := by
  intro D hD X hX
  have hF := frameHyp_of_band hband
  have hex : ∀ t ∈ D, ∃ (M N : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B (X t) M N b :=
    fun t ht => chart_has_phase hband hang (hD.1 ht) (hX.chart t ht)
  obtain ⟨t₀, ht₀⟩ := hD.2.2.2
  obtain ⟨M, N, b₀, hb₀⟩ := hex t₀ ht₀
  have hloc : ∀ t ∈ D, ∀ᶠ r in 𝓝 t,
      ((∃ b, HasPrimitivePhase B (X r) M N b) ↔ (∃ b, HasPrimitivePhase B (X t) M N b)) := by
    intro t ht
    obtain ⟨M', N', b', h'⟩ := hex t ht
    filter_upwards [phase_local hD.2.1 (family_fibers hX) (continuousOn_strength hF hX) ht h',
      hD.2.1.mem_nhds ht] with r hr hrD
    obtain ⟨m, n, c, hc⟩ := hex r hrD
    have hmn := hr m n c hc
    constructor
    · rintro ⟨b, hb⟩
      exact phase_of_pm h' (hr M N b hb)
    · rintro ⟨b, hb⟩
      have hMN := phase_unique h' hb
      apply phase_of_pm hc
      rcases hMN with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hmn with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
  set f : ℝ → Bool := fun t =>
    @decide (∃ b, HasPrimitivePhase B (X t) M N b) (Classical.propDecidable _)
  have hcontf : ContinuousOn f D := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, nhds_discrete Bool, Filter.tendsto_pure]
    filter_upwards [hloc t ht] with r hr
    exact decide_eq_decide.2 hr
  have hall : ∀ t ∈ D, ∃ b, HasPrimitivePhase B (X t) M N b := by
    intro t ht
    have := hD.2.2.1.isPreconnected.constant hcontf ht ht₀
    have h0 : f t₀ = true := by simp only [f, decide_eq_true_eq]; exact ⟨b₀, hb₀⟩
    rw [h0] at this
    simpa [f] using this
  refine ⟨M, N, hall, fun t ht m n b hb => ?_⟩
  obtain ⟨c, hc⟩ := hall t ht
  exact phase_unique hc hb

end QS.JointBoozer
