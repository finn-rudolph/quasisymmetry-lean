module

public import QS.Lib.CauchyKovalevskayaDefs
import QS.Lib.CauchyKovalevskayaLocal
import QS.Lib.CauchyKovalevskayaUnique
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.Compact

/-! The periodic Cauchy–Kovalevskaya theorem from local existence
(`QS/Lib/CauchyKovalevskayaLocal.lean`) and germ uniqueness (`QS/Lib/CauchyKovalevskayaUnique.lean`). Local solutions of one size exist about every initial
point (compactness of one period and translation by multiples of the period). Two of them agree
on their common box by germ uniqueness and the identity theorem, so they glue to one solution
on a strip. Uniqueness on common strips is the identity theorem again; periodicity is
uniqueness applied to the translate by one period. -/

public section

namespace QS

open Filter Topology Set

namespace CK

variable {L : ℝ} {F : Args → ℝ} {g h : ℝ → ℝ}

/-! ### Locality of the jet -/

private theorem jet_congr {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (huv : u =ᶠ[𝓝 q] v) :
    jet u q = jet v q := by
  simp only [jet, huv.eq_of_nhds, (d₁_eventuallyEq huv).eq_of_nhds,
    (d₂_eventuallyEq huv).eq_of_nhds, (d₂_eventuallyEq (d₁_eventuallyEq huv)).eq_of_nhds,
    (d₂_eventuallyEq (d₂_eventuallyEq huv)).eq_of_nhds]

private theorem d₁d₁_congr {u v : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (huv : u =ᶠ[𝓝 q] v) :
    d₁ (d₁ u) q = d₁ (d₁ v) q :=
  (d₁_eventuallyEq (d₁_eventuallyEq huv)).eq_of_nhds

/-! ### Translation along the initial line -/

private theorem d₁_shift (v : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    d₁ (fun q => v (q - a)) = fun q => d₁ v (q - a) := by
  funext q
  simp only [d₁, fderiv_comp_sub]

private theorem d₂_shift (v : ℝ × ℝ → ℝ) (a : ℝ × ℝ) :
    d₂ (fun q => v (q - a)) = fun q => d₂ v (q - a) := by
  funext q
  simp only [d₂, fderiv_comp_sub]

private theorem jet_shift (v : ℝ × ℝ → ℝ) (a q : ℝ × ℝ) :
    jet (fun q => v (q - a)) q = (q, (jet v (q - a)).2) := by
  simp only [jet, d₁_shift, d₂_shift]

private theorem F_shift (data : Data L F g h) (k : ℤ) (q : ℝ × ℝ)
    (w : ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : F (q - ((0 : ℝ), (k : ℝ) * L), w) = F (q, w) := by
  obtain ⟨t, s⟩ := q
  obtain ⟨z, p, r⟩ := w
  have hp : Function.Periodic (fun s => F ((t, s), z, p, r)) L := fun s =>
    data.F_periodic t s z p r
  have := hp.sub_int_mul_eq (x := s) k
  simpa only [Prod.mk_sub_mk, sub_zero] using this

/-- The translate of a local solution by an integer number of periods is a local solution. -/
private theorem shift_solves (data : Data L F g h) (k : ℤ) {U : Set (ℝ × ℝ)} {S : Set ℝ}
    {v : ℝ × ℝ → ℝ} (hv : AnalyticOnNhd ℝ v U) (he : ∀ q ∈ U, d₁ (d₁ v) q = F (jet v q))
    (hd : ∀ r ∈ S, v (0, r) = g r ∧ d₁ v (0, r) = h r) :
    AnalyticOnNhd ℝ (fun q => v (q - ((0 : ℝ), (k : ℝ) * L)))
        ((fun q => q - ((0 : ℝ), (k : ℝ) * L)) ⁻¹' U) ∧
      (∀ q ∈ (fun q => q - ((0 : ℝ), (k : ℝ) * L)) ⁻¹' U,
        d₁ (d₁ (fun q => v (q - ((0 : ℝ), (k : ℝ) * L)))) q =
          F (jet (fun q => v (q - ((0 : ℝ), (k : ℝ) * L))) q)) ∧
      ∀ r, r - k * L ∈ S → v ((0, r) - ((0 : ℝ), (k : ℝ) * L)) = g r ∧
        d₁ (fun q => v (q - ((0 : ℝ), (k : ℝ) * L))) (0, r) = h r := by
  set a : ℝ × ℝ := ((0 : ℝ), (k : ℝ) * L)
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun r hr => ?_⟩
  · have hs : AnalyticAt ℝ (fun x : ℝ × ℝ => x - a) q := analyticAt_id.sub analyticAt_const
    exact AnalyticAt.comp (g := v) (f := fun x : ℝ × ℝ => x - a) (hv _ hq) hs
  · have hq' : q - a ∈ U := hq
    rw [d₁_shift, d₁_shift, jet_shift]
    change d₁ (d₁ v) (q - a) = _
    rw [he _ hq']
    exact F_shift data k q _
  · obtain ⟨h1, h2⟩ := hd _ hr
    have e : ((0 : ℝ), r) - a = (0, r - k * L) := by simp [a]
    refine ⟨?_, ?_⟩
    · rw [e, h1, data.g_periodic.sub_int_mul_eq]
    · rw [d₁_shift]
      change d₁ v ((0, r) - a) = h r
      rw [e, h2, data.h_periodic.sub_int_mul_eq]

/-! ### Local solutions of one size -/

private theorem uniformLocal (data : Data L F g h) :
    ∃ ε > 0, ∃ η > 0, ∀ s : ℝ, ∃ v : ℝ × ℝ → ℝ,
      AnalyticOnNhd ℝ v (Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η)) ∧
      (∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η), d₁ (d₁ v) q = F (jet v q)) ∧
      ∀ r ∈ Ioo (s - η) (s + η), v (0, r) = g r ∧ d₁ v (0, r) = h r := by
  have loc := fun s₀ =>
    localExistence (data.g_analytic s₀) (data.h_analytic s₀) (data.F_analytic s₀)
  choose ε hε η hη V hVa hVe hVd using loc
  have cover : Icc 0 L ⊆ ⋃ s₀, Ioo (s₀ - η s₀ / 2) (s₀ + η s₀ / 2) := fun s _ =>
    mem_iUnion.2 ⟨s, by constructor <;> linarith [hη s]⟩
  obtain ⟨T, hT⟩ := isCompact_Icc.elim_finite_subcover _ (fun _ => isOpen_Ioo) cover
  have hL := data.period_pos
  have hne : T.Nonempty := by
    obtain ⟨s₀, hs₀, -⟩ := mem_iUnion₂.1 (hT ⟨le_rfl, hL.le⟩)
    exact ⟨s₀, hs₀⟩
  have hε' : 0 < T.inf' hne ε := (Finset.lt_inf'_iff _).2 fun i _ => hε i
  refine ⟨T.inf' hne ε, hε',
    T.inf' hne (fun i => η i / 2), (Finset.lt_inf'_iff _).2 fun i _ => by linarith [hη i],
    fun s => ?_⟩
  set k : ℤ := ⌊s / L⌋
  have hk : s - k * L ∈ Icc 0 L := by
    have h1 : (k : ℝ) ≤ s / L := Int.floor_le _
    have h2 : s / L < k + 1 := Int.lt_floor_add_one _
    have h1' : (k : ℝ) * L ≤ s := (le_div_iff₀ hL).1 h1
    have h2' : s < (k + 1) * L := (div_lt_iff₀ hL).1 h2
    constructor <;> nlinarith
  obtain ⟨s₀, hs₀T, hs₀⟩ := mem_iUnion₂.1 (hT hk)
  have hε0 : T.inf' hne ε ≤ ε s₀ := Finset.inf'_le _ hs₀T
  have hη0 : T.inf' hne (fun i => η i / 2) ≤ η s₀ / 2 :=
    Finset.inf'_le (fun i => η i / 2) hs₀T
  obtain ⟨ha, he, hd⟩ := shift_solves data k (hVa s₀) (hVe s₀) (hVd s₀)
  have sub : ∀ q ∈ Ioo (-T.inf' hne ε) (T.inf' hne ε) ×ˢ
      Ioo (s - T.inf' hne (fun i => η i / 2)) (s + T.inf' hne (fun i => η i / 2)),
      q ∈ (fun q => q - ((0 : ℝ), (k : ℝ) * L)) ⁻¹'
        (Ioo (-ε s₀) (ε s₀) ×ˢ Ioo (s₀ - η s₀) (s₀ + η s₀)) := by
    rintro ⟨t, r⟩ ⟨⟨ht1, ht2⟩, ⟨hr1, hr2⟩⟩
    obtain ⟨hs1, hs2⟩ := hs₀
    simp only [mem_preimage, Prod.mk_sub_mk, sub_zero, mem_prod, mem_Ioo]
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨fun q => V s₀ (q - ((0 : ℝ), (k : ℝ) * L)), fun q hq => ha q (sub q hq),
    fun q hq => he q (sub q hq), fun r hr => hd r ?_⟩
  have := sub (0, r) ⟨⟨by linarith, hε'⟩, hr⟩
  simpa only [mem_preimage, Prod.mk_sub_mk, sub_zero, mem_prod, mem_Ioo] using this.2

/-! ### Gluing -/

private theorem isOpen_box (ε η s : ℝ) : IsOpen (Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η)) :=
  isOpen_Ioo.prod isOpen_Ioo

private theorem convex_box (ε η s : ℝ) : Convex ℝ (Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η)) :=
  (convex_Ioo _ _).prod (convex_Ioo _ _)

private theorem glue (data : Data L F g h) {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (V : ℝ → ℝ × ℝ → ℝ)
    (hVa : ∀ s, AnalyticOnNhd ℝ (V s) (Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η)))
    (hVe : ∀ s, ∀ q ∈ Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η), d₁ (d₁ (V s)) q = F (jet (V s) q))
    (hVd : ∀ s, ∀ r ∈ Ioo (s - η) (s + η), V s (0, r) = g r ∧ d₁ (V s) (0, r) = h r) :
    Solution F g h ε (fun q => V q.2 q) := by
  -- two local solutions agree on their common box
  have compat : ∀ s s', s' ∈ Ioo (s - η) (s + η) →
      EqOn (V s) (V s') ((Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η)) ∩
        (Ioo (-ε) ε ×ˢ Ioo (s' - η) (s' + η))) := by
    intro s s' hs'
    have m0 : (0 : ℝ) ∈ Ioo (-ε) ε := by constructor <;> linarith
    have mem : ((0 : ℝ), s') ∈ Ioo (-ε) ε ×ˢ Ioo (s - η) (s + η) := ⟨m0, hs'⟩
    have mem' : ((0 : ℝ), s') ∈ Ioo (-ε) ε ×ˢ Ioo (s' - η) (s' + η) :=
      ⟨m0, by constructor <;> linarith⟩
    have at_s : ∀ σ, ((0 : ℝ), s') ∈ Ioo (-ε) ε ×ˢ Ioo (σ - η) (σ + η) →
        SolutionAt F g h s' (V σ) := fun σ hm =>
      ⟨hVa σ _ hm, Filter.mem_of_superset ((isOpen_box ε η σ).mem_nhds hm) (hVe σ),
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hm.2) (hVd σ)⟩
    have germ := germUniqueness (data.F_analytic s') (at_s s mem) (at_s s' mem')
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      ((hVa s).mono inter_subset_left) ((hVa s').mono inter_subset_right)
      ((convex_box ε η s).inter (convex_box ε η s')).isPreconnected ⟨mem, mem'⟩ germ
  have mem_box : ∀ q₀ ∈ strip ε, q₀ ∈ Ioo (-ε) ε ×ˢ Ioo (q₀.2 - η) (q₀.2 + η) :=
    fun q₀ hq₀ => ⟨hq₀.1, by constructor <;> linarith⟩
  -- near each point of the strip the glued function is one local solution
  have loc : ∀ q₀ ∈ strip ε, (fun q => V q.2 q) =ᶠ[𝓝 q₀] V q₀.2 := by
    intro q₀ hq₀
    filter_upwards [(isOpen_box ε η q₀.2).mem_nhds (mem_box q₀ hq₀)] with q hq
    have hq' : q ∈ Ioo (-ε) ε ×ˢ Ioo (q.2 - η) (q.2 + η) :=
      ⟨hq.1, by constructor <;> linarith⟩
    exact (compat q₀.2 q.2 hq.2 ⟨hq, hq'⟩).symm
  have line : ∀ s : ℝ, ((0 : ℝ), s) ∈ strip ε := fun s =>
    ⟨by constructor <;> linarith, mem_univ _⟩
  refine ⟨hε, fun q₀ hq₀ => (hVa q₀.2 q₀ (mem_box q₀ hq₀)).congr (loc q₀ hq₀).symm,
    fun q₀ hq₀ => ?_, fun s => ?_, fun s => ?_⟩
  · rw [d₁d₁_congr (loc q₀ hq₀), jet_congr (loc q₀ hq₀)]
    exact hVe q₀.2 q₀ (mem_box q₀ hq₀)
  · exact (hVd s s (mem_box _ (line s)).2).1
  · rw [(d₁_eventuallyEq (loc _ (line s))).eq_of_nhds]
    exact (hVd s s (mem_box _ (line s)).2).2

/-! ### The periodic theorem -/

private theorem isOpen_strip (δ : ℝ) : IsOpen (strip δ) := isOpen_Ioo.prod isOpen_univ

private theorem convex_strip (δ : ℝ) : Convex ℝ (strip δ) := (convex_Ioo _ _).prod convex_univ

private theorem Solution.solutionAt {δ : ℝ} {u : ℝ × ℝ → ℝ} (hu : Solution F g h δ u) (s : ℝ) :
    SolutionAt F g h s u := by
  have mem : ((0 : ℝ), s) ∈ strip δ := ⟨⟨by linarith [hu.width], hu.width⟩, mem_univ _⟩
  exact ⟨hu.analytic _ mem, Filter.mem_of_superset ((isOpen_strip δ).mem_nhds mem) hu.equation,
    Filter.Eventually.of_forall fun r => ⟨hu.value r, hu.velocity r⟩⟩

/-- `QS.CauchyKovalevskaya`, from the two local theorems. -/
theorem periodicCauchyKovalevskaya (data : Data L F g h) :
    ∃ (δ : ℝ) (u : ℝ × ℝ → ℝ), Solution F g h δ u ∧ PeriodicOnStrip L δ u ∧
      (∀ s v, SolutionAt F g h s v → u =ᶠ[𝓝 (0, s)] v) ∧
      ∀ (ε : ℝ) (v : ℝ × ℝ → ℝ), Solution F g h ε v →
        Set.EqOn u v (strip δ ∩ strip ε) := by
  obtain ⟨ε, hε, η, hη, loc⟩ := uniformLocal data
  choose V hVa hVe hVd using loc
  have sol := glue data hε hη V hVa hVe hVd
  set u : ℝ × ℝ → ℝ := fun q => V q.2 q
  have germ : ∀ s v, SolutionAt F g h s v → u =ᶠ[𝓝 (0, s)] v := fun s v hv =>
    germUniqueness (data.F_analytic s) (sol.solutionAt s) hv
  have uniq : ∀ (ε' : ℝ) (v : ℝ × ℝ → ℝ), Solution F g h ε' v →
      Set.EqOn u v (strip ε ∩ strip ε') := by
    intro ε' v hv
    have m : ((0 : ℝ), (0 : ℝ)) ∈ strip ε ∩ strip ε' :=
      ⟨⟨⟨by linarith, hε⟩, mem_univ _⟩, ⟨⟨by linarith [hv.width], hv.width⟩, mem_univ _⟩⟩
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (sol.analytic.mono inter_subset_left) (hv.analytic.mono inter_subset_right)
      ((convex_strip ε).inter (convex_strip ε')).isPreconnected m
      (germ 0 v (hv.solutionAt 0))
  refine ⟨ε, u, sol, ?_, germ, uniq⟩
  -- periodicity: the translate by one period is a solution on the same strip
  obtain ⟨ha, he, hd⟩ := shift_solves data (-1) sol.analytic sol.equation
    (S := univ) fun r _ => ⟨sol.value r, sol.velocity r⟩
  have pre : (fun q : ℝ × ℝ => q - ((0 : ℝ), ((-1 : ℤ) : ℝ) * L)) ⁻¹' strip ε = strip ε := by
    ext ⟨t, r⟩
    simp [strip]
  rw [pre] at ha he
  have shifted : Solution F g h ε (fun q => u (q - ((0 : ℝ), ((-1 : ℤ) : ℝ) * L))) :=
    ⟨hε, ha, he, fun r => (hd r (mem_univ _)).1, fun r => (hd r (mem_univ _)).2⟩
  intro t ht s
  have hts : (t, s) ∈ strip ε ∩ strip ε := ⟨⟨ht, mem_univ _⟩, ⟨ht, mem_univ _⟩⟩
  have := uniq ε _ shifted hts
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, Prod.mk_sub_mk, sub_zero,
    sub_neg_eq_add] at this
  exact this.symm

end CK

end QS
