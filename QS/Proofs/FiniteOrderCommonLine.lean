module

public import QS.Statements.FiniteOrderCommonLine
import QS.Proofs.SymmetryOfMatch
public import QS.Proofs.JointBoozerPhase
import QS.Proofs.ProfileForceFreeRotation
import QS.Proofs.PropagateFlat
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Order.Interval.Set.OrdConnected
import Mathlib.Topology.Order.IntermediateValue

/-! A common direction at a finite-order frontier (`statements/FiniteOrderCommonLine.md`).

Work at fixed angles. If two smooth functions agree in derivatives below order `n` at `t₀` and
differ at order `n`, then they differ on a punctured neighbourhood of `t₀` (`ne_near`, by
induction with Rolle's theorem). Its contrapositive is `iteratedDeriv_eq_of_close`.

* For varying leaves, apply `ne_near` at two angles where the first nonconstant jet differs.
* On the known side use `SymmetryOfMatch.proof` and `norm_sq_rotateVector`. At `t₀` use the
  order-zero jet.
* On the other side, `common_pair` gives a common primitive pair by the argument of
  `fixedPhaseLine` with the angular leaves supplied pointwise. Comparing the jets gives
  `M' N = N' M`. Invariance along `(N, M)` follows directly (`invariant_of_side`).
* For all derivatives of the generator use `matchesRotationToAllOrders_of_below` in
  `PropagateFlat`.

The lemma `common_line` handles both sides of `t₀`. The mirror statement `CommonLine.above`
covers the second alternative of `FrontierSetting.known`. -/

namespace QS

public section

namespace CommonLine

open Filter Topology Set JointBoozer
open scoped ContDiff

/-! ### One variable -/

/-- Two smooth functions whose derivatives at `t₀` agree below order `n` and differ at order `n`
differ on a punctured neighbourhood of `t₀`. -/
theorem ne_near {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (n : ℕ) :
    ∀ {f h : ℝ → ℝ}, ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ h U →
      (∀ j < n, iteratedDeriv j f t₀ = iteratedDeriv j h t₀) →
      iteratedDeriv n f t₀ ≠ iteratedDeriv n h t₀ →
      ∃ ε > 0, ∀ t, 0 < |t - t₀| → |t - t₀| < ε → f t ≠ h t := by
  induction n with
  | zero =>
    intro f h hf hh _ hne
    rw [iteratedDeriv_zero, iteratedDeriv_zero] at hne
    have hc : ContinuousAt (fun t => f t - h t) t₀ :=
      (hf.continuousOn.sub hh.continuousOn).continuousAt (hU.mem_nhds ht₀)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_ne (sub_ne_zero.2 hne))
    exact ⟨ε, hε, fun t _ ht => sub_ne_zero.1 (hball (by rwa [Real.dist_eq]))⟩
  | succ n ih =>
    intro f h hf hh heq hne
    obtain ⟨hfd, hf'⟩ := (contDiffOn_infty_iff_deriv_of_isOpen hU).1 hf
    obtain ⟨hhd, hh'⟩ := (contDiffOn_infty_iff_deriv_of_isOpen hU).1 hh
    rw [iteratedDeriv_succ', iteratedDeriv_succ'] at hne
    obtain ⟨ε, hε, hd⟩ := ih hf' hh' (fun j hj => by
      have := heq (j + 1) (by omega)
      rwa [iteratedDeriv_succ', iteratedDeriv_succ'] at this) hne
    have h0 : f t₀ = h t₀ := by simpa using heq 0 (by omega)
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU t₀ ht₀
    have hmem : ∀ c, |c - t₀| < r → c ∈ U := fun c hc =>
      hball (by rwa [Metric.mem_ball, Real.dist_eq])
    have key : ∀ a b, a < b → (∀ c ∈ Icc a b, |c - t₀| < min ε r) →
        (∀ c ∈ Ioo a b, 0 < |c - t₀|) → f a - h a = f b - h b → False := by
      intro a b hab hin hpos hfab
      have hcont : ContinuousOn (fun x => f x - h x) (Icc a b) :=
        (hf.continuousOn.sub hh.continuousOn).mono
          (fun c hc => hmem c ((hin c hc).trans_le (min_le_right _ _)))
      obtain ⟨c, hc, hdc⟩ := exists_deriv_eq_zero hab hcont hfab
      have hcin := hin c (Ioo_subset_Icc_self hc)
      have hcU : U ∈ 𝓝 c := hU.mem_nhds (hmem c (hcin.trans_le (min_le_right _ _)))
      rw [deriv_fun_sub (hfd.differentiableAt hcU) (hhd.differentiableAt hcU), sub_eq_zero] at hdc
      exact hd c (hpos c hc) (hcin.trans_le (min_le_left _ _)) hdc
    have hεr : 0 < min ε r := lt_min hε hr
    refine ⟨min ε r, hεr, fun t ht0 ht hft => ?_⟩
    have hm := abs_lt.1 ht
    rcases lt_or_gt_of_ne (sub_ne_zero.1 (abs_pos.1 ht0)) with hlt | hgt
    · refine key t t₀ hlt (fun c hc => abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        (fun c hc => abs_pos.2 (sub_ne_zero.2 hc.2.ne)) (by rw [hft, h0, sub_self, sub_self])
    · refine key t₀ t hgt (fun c hc => abs_lt.2 ⟨by linarith [hc.1], by linarith [hc.2]⟩)
        (fun c hc => abs_pos.2 (sub_ne_zero.2 hc.1.ne')) (by rw [hft, h0, sub_self, sub_self])

/-- Agreement at points arbitrarily close to `t₀` forces agreement of the first derivative
that is not yet known to agree. -/
theorem iteratedDeriv_eq_of_close {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {n : ℕ}
    {f h : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f U) (hh : ContDiffOn ℝ ∞ h U)
    (heq : ∀ j < n, iteratedDeriv j f t₀ = iteratedDeriv j h t₀)
    (hclose : ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ f t = h t) :
    iteratedDeriv n f t₀ = iteratedDeriv n h t₀ := by
  by_contra hne
  obtain ⟨ε, hε, hd⟩ := ne_near hU ht₀ n hf hh heq hne
  obtain ⟨t, h1, h2, h3⟩ := hclose ε hε
  exact hd t h1 h2 h3

theorem close_below {I : Set ℝ} (hI : IsOpen I) {t₀ : ℝ} (ht₀ : t₀ ∈ I) {P : ℝ → Prop}
    (hP : ∀ t ∈ I, t < t₀ → P t) : ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ P t := by
  intro ε hε
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hI t₀ ht₀
  have hm : 0 < min ε r := lt_min hε hr
  have hd : |t₀ - min ε r / 2 - t₀| = min ε r / 2 := by
    rw [show t₀ - min ε r / 2 - t₀ = -(min ε r / 2) by ring, abs_neg, abs_of_pos (by positivity)]
  refine ⟨t₀ - min ε r / 2, ?_, ?_, hP _ (hball ?_) (by linarith)⟩
  · rw [hd]; positivity
  · rw [hd]; linarith [min_le_left ε r]
  · rw [Metric.mem_ball, Real.dist_eq, hd]; linarith [min_le_right ε r]

theorem close_above {δ : ℝ} (hδ : 0 < δ) {t₀ : ℝ} {P : ℝ → Prop}
    (hP : ∀ t, t₀ < t → t < t₀ + δ → P t) :
    ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ P t := by
  intro ε hε
  have hm : 0 < min ε δ := lt_min hε hδ
  have hd : |t₀ + min ε δ / 2 - t₀| = min ε δ / 2 := by
    rw [show t₀ + min ε δ / 2 - t₀ = min ε δ / 2 by ring, abs_of_pos (by positivity)]
  refine ⟨t₀ + min ε δ / 2, ?_, ?_, hP _ (by linarith) (by linarith [min_le_right ε δ])⟩
  · rw [hd]; positivity
  · rw [hd]; linarith [min_le_left ε δ]

/-! ### Orders of the strength jet -/

theorem exists_first_order {P : ℕ → Prop} (h0 : P 0) (hn : ∃ n, ¬ P n) :
    ∃ m, P m ∧ ¬ P (m + 1) := by
  by_contra hc
  push Not at hc
  obtain ⟨n, hn⟩ := hn
  have hall : ∀ k, P k := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih => exact hc k ih
  exact hn (hall n)

theorem jet_step {B : E3 → E3} {X : ℝ → ℝ × ℝ → E3} {t₀ : ℝ} {m : ℕ}
    (hm : HasFluxStrengthJet B X t₀ m) (hm1 : ¬ HasFluxStrengthJet B X t₀ (m + 1)) :
    ∃ u₁ u₂ : ℝ × ℝ, iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₁)) t₀ ≠
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₂)) t₀ := by
  by_contra hc
  push Not at hc
  apply hm1
  intro j hj u u'
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · exact hm j (by omega) u u'
  · exact hc u u'

/-- A function of the angles invariant along two independent integral directions is constant. -/
theorem const_of_two_lines {a : ℝ × ℝ → ℝ} {M N M' N' : ℤ}
    (hdet : (M' : ℝ) * N - N' * M ≠ 0)
    (hk : ∀ (u : ℝ × ℝ) (v : ℝ), a (u + v • ((N : ℝ), (M : ℝ))) = a u)
    (hk' : ∀ (u : ℝ × ℝ) (v : ℝ), a (u + v • ((N' : ℝ), (M' : ℝ))) = a u) (u w : ℝ × ℝ) :
    a u = a w := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α * ((M' : ℝ) * N - N' * M) = (w.1 - u.1) * M' - N' * (w.2 - u.2) :=
    ⟨_, div_mul_cancel₀ _ hdet⟩
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β * ((M' : ℝ) * N - N' * M) = N * (w.2 - u.2) - M * (w.1 - u.1) :=
    ⟨_, div_mul_cancel₀ _ hdet⟩
  have hw : w = (u + β • ((N' : ℝ), (M' : ℝ))) + α • ((N : ℝ), (M : ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      apply mul_right_cancel₀ hdet
      linear_combination (-(N : ℝ)) * hα + (-(N' : ℝ)) * hβ
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      apply mul_right_cancel₀ hdet
      linear_combination (-(M : ℝ)) * hα + (-(M' : ℝ)) * hβ
  rw [hw, hk, hk']

/-! ### The family and its leaves -/

theorem contDiffOn_strength {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} (hB : ContDiffOn ℝ ∞ B V) (hX : IsJointFamily V B s I X)
    (u : ℝ × ℝ) : ContDiffOn ℝ ∞ (fun t => strengthSq B (X t u)) I := by
  have h1 : ContDiffOn ℝ ∞ (fun t => X t u) I :=
    hX.smooth.comp ((contDiff_id.prodMk contDiff_const :
      ContDiff ℝ ∞ fun t : ℝ => (t, u)).contDiffOn) (fun t ht => ⟨ht, trivial⟩)
  have h2 : ContDiffOn ℝ ∞ (strengthSq B) V := hB.norm_sq ℝ
  exact h2.comp h1 (fun t ht => (chart_mem (hX.chart t ht) u).1)

theorem orbit_eq {Φ : ℝ → E3 → E3} {Z : E3 → E3} {Y : ℝ × ℝ → E3} {M N : ℤ}
    (h : HasAngularOrbit Φ Z Y M N 1) (u : ℝ × ℝ) (v : ℝ) :
    Φ v (Y u) = Y (u + v • ((N : ℝ), (M : ℝ))) := by
  have := (h u).2 v
  simpa using this

/-- A quasisymmetric leaf whose strength varies has a primitive phase in every joint chart. -/
theorem leaf_phase {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {Y : ℝ × ℝ → E3}
    (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t)) (hY : IsJointChart (leaf V s t) B s Y)
    (hqs : IsQuasisymmetricOn (leaf V s t) B s) {u₁ u₂ : ℝ × ℝ}
    (hvar : strengthSq B (Y u₁) ≠ strengthSq B (Y u₂)) :
    ∃ (M N : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B Y M N b := by
  obtain ⟨X', M, N, b, hX', hc, -, hper, hb⟩ := hqs
  have hnc : ∃ a c : ℝ, b a ≠ b c := by
    by_contra hcon
    push Not at hcon
    apply hvar
    obtain ⟨w₁, hw₁⟩ : Y u₁ ∈ Set.range X' := hX'.range_eq ▸ chart_mem hY u₁
    obtain ⟨w₂, hw₂⟩ : Y u₂ ∈ Set.range X' := hX'.range_eq ▸ chart_mem hY u₂
    unfold strengthSq
    rw [← hw₁, ← hw₂, hb, hb, hcon _ ((M : ℝ) * w₂.1 - N * w₂.2)]
  obtain ⟨L, hL, d, hd⟩ := leaf_change hF hcpt hX' hY
  exact phase_change ⟨hc, hper, hnc, hb⟩ hL hd

/-- On a connected interval of a family where every chart carries a primitive phase, one pair
serves every chart. The argument of `JointBoozer.fixedPhaseLine`, with the phases given. -/
theorem common_pair {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
    (hF : FrameHyp V B s) (hD : IsOpen D) (hDc : IsPreconnected D) {t₁ : ℝ} (ht₁ : t₁ ∈ D)
    (hX : IsJointFamily V B s D X)
    (hex : ∀ t ∈ D, ∃ (M N : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B (X t) M N b) :
    ∃ M N : ℤ, ∀ t ∈ D, ∃ b, HasPrimitivePhase B (X t) M N b := by
  obtain ⟨M, N, b₀, hb₀⟩ := hex t₁ ht₁
  have hloc : ∀ t ∈ D, ∀ᶠ r in 𝓝 t,
      ((∃ b, HasPrimitivePhase B (X r) M N b) ↔ (∃ b, HasPrimitivePhase B (X t) M N b)) := by
    intro t ht
    obtain ⟨M', N', b', h'⟩ := hex t ht
    filter_upwards [phase_local hD (family_fibers hX) (continuousOn_strength hF hX) ht h',
      hD.mem_nhds ht] with r hr hrD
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
  refine ⟨M, N, fun t ht => ?_⟩
  have := hDc.constant hcontf ht ht₁
  have h0 : f t₁ = true := by simp only [f, decide_eq_true_eq]; exact ⟨b₀, hb₀⟩
  rw [h0] at this
  simpa [f] using this

/-- On a known side where the generators match, the translation preserves the strength
(`SymmetryOfMatch`). -/
theorem side_invariant {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀) {K : Set ℝ} (hK : IsBandInterval I K)
    (hm : MatchesRotationOn V s K Z o e) :
    ∀ x ∈ V, s x ∈ K → ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x := by
  obtain ⟨hsym, hΦ⟩ :=
    SymmetryOfMatch.proof V B p s I h.band X M N Φ Z h.translation o e h.unit _ hK hm
  intro x hx hxK v
  have hxE : x ∈ {x ∈ V | s x ∈ K} := ⟨hx, hxK⟩
  rw [hΦ v hxE]
  unfold strengthSq
  rw [(hsym v).2.1 x hxE, ProfileForceFree.norm_sq_rotateVector h.unit]

/-- The first order where the jet is not constant, two angles where it differs, and a
punctured neighbourhood of varying leaves. -/
theorem radius {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀) (jet0 : HasFluxStrengthJet B X t₀ 0)
    (hn : ∃ n, ¬ HasFluxStrengthJet B X t₀ n) :
    ∃ (m : ℕ) (u₁ u₂ : ℝ × ℝ),
      (∀ u w, ∀ j < m + 1, iteratedDeriv j (fun t => strengthSq B (X t u)) t₀ =
        iteratedDeriv j (fun t => strengthSq B (X t w)) t₀) ∧
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₁)) t₀ ≠
        iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₂)) t₀ ∧
      ∃ δ > 0, Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
        ∀ t, 0 < |t - t₀| → |t - t₀| < δ → strengthSq B (X t u₁) ≠ strengthSq B (X t u₂) := by
  have hI := h.band.label.interval_open
  have hg := contDiffOn_strength h.band.equilibrium.field_smooth h.translation.family
  obtain ⟨m, hm, hm1⟩ := exists_first_order jet0 hn
  obtain ⟨u₁, u₂, hne⟩ := jet_step hm hm1
  have hjm : ∀ u w, ∀ j < m + 1, iteratedDeriv j (fun t => strengthSq B (X t u)) t₀ =
      iteratedDeriv j (fun t => strengthSq B (X t w)) t₀ :=
    fun u w j hj => hm j (by omega) u w
  obtain ⟨ε, hε, hvar⟩ := ne_near hI h.mem (m + 1) (hg u₁) (hg u₂) (hjm u₁ u₂) hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hI t₀ h.mem
  refine ⟨m, u₁, u₂, hjm, hne, min ε r, lt_min hε hr, fun t ht => hball ?_,
    fun t h1 h2 => hvar t h1 (h2.trans_le (min_le_left _ _))⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2, min_le_right ε r]

/-- On a side of varying leaves: a common primitive pair there, parallel to the
translation by the first nonconstant jet, so the strength is invariant along `(N, M)`. -/
theorem invariant_of_side {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀) {m : ℕ} {u₁ u₂ : ℝ × ℝ}
    (hjm : ∀ u w, ∀ j < m + 1, iteratedDeriv j (fun t => strengthSq B (X t u)) t₀ =
      iteratedDeriv j (fun t => strengthSq B (X t w)) t₀)
    (hne : iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₁)) t₀ ≠
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t u₂)) t₀)
    (ha_k : ∀ u (v : ℝ),
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ))))) t₀ =
        iteratedDeriv (m + 1) (fun t => strengthSq B (X t u)) t₀)
    {D : Set ℝ} (hDo : IsOpen D) (hDc : IsPreconnected D) (hDI : D ⊆ I) {t₁ : ℝ} (ht₁ : t₁ ∈ D)
    (hDclose : ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ t ∈ D)
    (hDvar : ∀ t ∈ D, strengthSq B (X t u₁) ≠ strengthSq B (X t u₂)) :
    ∀ t ∈ D, ∀ u (v : ℝ),
      strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ)))) = strengthSq B (X t u) := by
  have hI := h.band.label.interval_open
  have hX := h.translation.family
  have hF := frameHyp_of_band h.band
  have hg := contDiffOn_strength h.band.equilibrium.field_smooth hX
  have hex : ∀ t ∈ D, ∃ (M' N' : ℤ) (b : ℝ → ℝ), HasPrimitivePhase B (X t) M' N' b :=
    fun t ht => leaf_phase hF (h.band.label.compact t (hDI ht)) (hX.chart t (hDI ht))
      (h.quasisymmetric t (hDI ht)) (hDvar t ht)
  have hXD : IsJointFamily V B s D X :=
    ⟨hX.smooth.mono (Set.prod_mono hDI subset_rfl), fun t ht => hX.chart t (hDI ht)⟩
  obtain ⟨M', N', hph⟩ := common_pair hF hDo hDc ht₁ hXD hex
  have hinv' : ∀ t ∈ D, ∀ u (v : ℝ),
      strengthSq B (X t (u + v • ((N' : ℝ), (M' : ℝ)))) = strengthSq B (X t u) := by
    intro t ht u v
    obtain ⟨b, hb⟩ := hph t ht
    unfold strengthSq
    rw [hb.2.2.2, hb.2.2.2]
    congr 2
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have ha_k' : ∀ u (v : ℝ),
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t (u + v • ((N' : ℝ), (M' : ℝ))))) t₀ =
        iteratedDeriv (m + 1) (fun t => strengthSq B (X t u)) t₀ :=
    fun u v => iteratedDeriv_eq_of_close hI h.mem (hg _) (hg _) (hjm _ _) (fun ε hε => by
      obtain ⟨t, h1, h2, ht⟩ := hDclose ε hε
      exact ⟨t, h1, h2, hinv' t ht u v⟩)
  have hpar : (M' : ℝ) * N - N' * M = 0 := by
    by_contra hdet
    exact hne (const_of_two_lines
      (a := fun u => iteratedDeriv (m + 1) (fun t => strengthSq B (X t u)) t₀) hdet ha_k ha_k'
      u₁ u₂)
  intro t ht u v
  obtain ⟨b, hb⟩ := hph t ht
  unfold strengthSq
  rw [hb.2.2.2, hb.2.2.2]
  congr 2
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination v * hpar

/-- Parts 1 and 2 of `FiniteOrderCommonLine` for a known side below or above `t₀`. -/
theorem common_line {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀) (jet0 : HasFluxStrengthJet B X t₀ 0)
    (hn : ∃ n, ¬ HasFluxStrengthJet B X t₀ n) {K : Set ℝ}
    (hside : K = I ∩ Set.Iio t₀ ∨ K = I ∩ Set.Ioi t₀) (hm : MatchesRotationOn V s K Z o e) :
    ∃ δ : ℝ, 0 < δ ∧ Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      (∀ t : ℝ, 0 < |t - t₀| → |t - t₀| < δ → ¬ HasConstantStrength (leaf V s t) B) ∧
      (∀ x ∈ V, |s x - t₀| < δ → ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x) := by
  have hI := h.band.label.interval_open
  have hX := h.translation.family
  have hg := contDiffOn_strength h.band.equilibrium.field_smooth hX
  obtain ⟨m, u₁, u₂, hjm, hne, δ, hδ0, hsub, hvary⟩ := radius h jet0 hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hI t₀ h.mem
  have horb : ∀ t ∈ I, ∀ u (v : ℝ), strengthSq B (Φ v (X t u)) =
      strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ)))) :=
    fun t ht u v => by rw [orbit_eq (h.translation.orbit t ht) u v]
  -- the known side: a band interval with points close to t₀
  have hK : IsBandInterval I K ∧ ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ t ∈ K := by
    have hcl : ∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ t ∈ K := by
      rcases hside with rfl | rfl
      · exact close_below hI h.mem (fun t ht hlt => ⟨ht, hlt⟩)
      · intro ε hε
        obtain ⟨t, h1, h2, ht⟩ := close_above hr (P := fun t => t ∈ I ∩ Set.Ioi t₀)
          (fun t h1 h2 => ⟨hball (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith), h1⟩) ε hε
        exact ⟨t, h1, h2, ht⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hcl⟩
    · rcases hside with rfl | rfl <;> exact Set.inter_subset_left
    · rcases hside with rfl | rfl
      · exact hI.inter isOpen_Iio
      · exact hI.inter isOpen_Ioi
    · rcases hside with rfl | rfl
      · exact h.band.label.interval_connected.inter Set.ordConnected_Iio
      · exact h.band.label.interval_connected.inter Set.ordConnected_Ioi
    · obtain ⟨t, -, -, ht⟩ := hcl 1 one_pos
      exact ⟨t, ht⟩
  have hknown := side_invariant h hK.1 hm
  have hinvK : ∀ t ∈ K, ∀ u (v : ℝ),
      strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ)))) = strengthSq B (X t u) := by
    intro t ht u v
    have hmem := chart_mem (hX.chart t (hK.1.1 ht)) u
    rw [← horb t (hK.1.1 ht) u v]
    exact hknown _ hmem.1 (by rw [hmem.2]; exact ht) v
  -- Invariance on the known side
  have ha_k : ∀ u (v : ℝ),
      iteratedDeriv (m + 1) (fun t => strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ))))) t₀ =
        iteratedDeriv (m + 1) (fun t => strengthSq B (X t u)) t₀ :=
    fun u v => iteratedDeriv_eq_of_close hI h.mem (hg _) (hg _) (hjm _ _) (fun ε hε => by
      obtain ⟨t, h1, h2, ht⟩ := hK.2 ε hε
      exact ⟨t, h1, h2, hinvK t ht u v⟩)
  -- Invariance on the other side
  have hother : ∀ t, 0 < |t - t₀| → |t - t₀| < δ → t ∉ K → ∀ u (v : ℝ),
      strengthSq B (X t (u + v • ((N : ℝ), (M : ℝ)))) = strengthSq B (X t u) := by
    have hside' : ∃ D : Set ℝ, IsOpen D ∧ IsPreconnected D ∧ D ⊆ I ∧
        (t₀ + δ / 2 ∈ D ∨ t₀ - δ / 2 ∈ D) ∧
        (∀ ε > 0, ∃ t, 0 < |t - t₀| ∧ |t - t₀| < ε ∧ t ∈ D) ∧
        (∀ t ∈ D, 0 < |t - t₀| ∧ |t - t₀| < δ) ∧
        ∀ t, 0 < |t - t₀| → |t - t₀| < δ → t ∉ K → t ∈ D := by
      rcases hside with rfl | rfl
      · refine ⟨Set.Ioo t₀ (t₀ + δ), isOpen_Ioo, isPreconnected_Ioo,
          fun t ht => hsub ⟨by linarith [ht.1], ht.2⟩, Or.inl ⟨by linarith, by linarith⟩,
          close_above hδ0 (fun t h1 h2 => ⟨h1, h2⟩), fun t ht => ?_, fun t h1 h2 hK => ?_⟩
        · rw [abs_of_pos (sub_pos.2 ht.1)]
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        · have hm2 := abs_lt.1 h2
          have htI : t ∈ I := hsub ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
          have hlt : ¬ t < t₀ := fun hlt => hK ⟨htI, hlt⟩
          have hne' : t ≠ t₀ := fun he => by rw [he, sub_self, abs_zero] at h1; exact lt_irrefl _ h1
          exact ⟨lt_of_le_of_ne (not_lt.1 hlt) hne'.symm, by linarith [hm2.2]⟩
      · refine ⟨Set.Ioo (t₀ - δ) t₀, isOpen_Ioo, isPreconnected_Ioo,
          fun t ht => hsub ⟨ht.1, by linarith [ht.2]⟩, Or.inr ⟨by linarith, by linarith⟩,
          ?_, fun t ht => ?_, fun t h1 h2 hK => ?_⟩
        · intro ε hε
          have hm : 0 < min ε δ := lt_min hε hδ0
          have hd : |t₀ - min ε δ / 2 - t₀| = min ε δ / 2 := by
            rw [show t₀ - min ε δ / 2 - t₀ = -(min ε δ / 2) by ring, abs_neg,
              abs_of_pos (by positivity)]
          refine ⟨t₀ - min ε δ / 2, ?_, ?_, ⟨by linarith [min_le_right ε δ], by linarith⟩⟩
          · rw [hd]; positivity
          · rw [hd]; linarith [min_le_left ε δ]
        · rw [abs_of_neg (sub_neg.2 ht.2)]
          exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
        · have hm2 := abs_lt.1 h2
          have htI : t ∈ I := hsub ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
          have hgt : ¬ t₀ < t := fun hgt => hK ⟨htI, hgt⟩
          have hne' : t ≠ t₀ := fun he => by rw [he, sub_self, abs_zero] at h1; exact lt_irrefl _ h1
          exact ⟨by linarith [hm2.1], lt_of_le_of_ne (not_lt.1 hgt) hne'⟩
    obtain ⟨D, hDo, hDc, hDI, hD1, hDclose, hDin, hDcov⟩ := hside'
    have hDvar : ∀ t ∈ D, strengthSq B (X t u₁) ≠ strengthSq B (X t u₂) := fun t ht =>
      hvary t (hDin t ht).1 (hDin t ht).2
    have hD := fun {t₁ : ℝ} (ht₁ : t₁ ∈ D) =>
      invariant_of_side h hjm hne ha_k hDo hDc hDI ht₁ hDclose hDvar
    intro t h1 h2 htK
    rcases hD1 with ht₁ | ht₁
    · exact hD ht₁ t (hDcov t h1 h2 htK)
    · exact hD ht₁ t (hDcov t h1 h2 htK)
  refine ⟨δ, hδ0, hsub, ?_, ?_⟩
  · -- The strength varies on the nearby leaves off the joining leaf.
    intro t h1 h2 hconst
    have hm2 := abs_lt.1 h2
    have htI : t ∈ I := hsub ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
    apply hvary t h1 h2
    unfold strengthSq
    rw [hconst _ (chart_mem (hX.chart t htI) u₁) _ (chart_mem (hX.chart t htI) u₂)]
  · -- The translation preserves strength throughout this neighbourhood.
    intro x hx hxδ v
    have hxl : x ∈ leaf V s (s x) := ⟨hx, rfl⟩
    generalize s x = t at hxl hxδ
    have hm2 := abs_lt.1 hxδ
    have htI : t ∈ I := hsub ⟨by linarith [hm2.1], by linarith [hm2.2]⟩
    rw [← (hX.chart t htI).range_eq] at hxl
    obtain ⟨u, rfl⟩ := hxl
    rw [horb t htI u v]
    by_cases ht0 : t = t₀
    · have := jet0 0 le_rfl (u + v • ((N : ℝ), (M : ℝ))) u
      simp only [iteratedDeriv_zero] at this
      rw [ht0]
      exact this
    by_cases htK : t ∈ K
    · exact hinvK t htK u v
    · exact hother t (abs_pos.2 (sub_ne_zero.2 ht0)) hxδ htK u v

/-- The common-line result with the known side above `t₀`, the mirror of `QS.FiniteOrderCommonLine`. -/
theorem above {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting V B p s I X M N Φ Z o e t₀)
    (hm : MatchesRotationOn V s (I ∩ Set.Ioi t₀) Z o e)
    (hjet : HasFluxStrengthJet B X t₀ 0 ∧ ∃ n, ¬ HasFluxStrengthJet B X t₀ n) :
    ∃ δ : ℝ, 0 < δ ∧ Set.Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      (∀ t : ℝ, 0 < |t - t₀| → |t - t₀| < δ → ¬ HasConstantStrength (leaf V s t) B) ∧
      (∀ x ∈ V, |s x - t₀| < δ → ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x) ∧
      MatchesRotationToAllOrders (leaf V s t₀) Z o e := by
  obtain ⟨δ, hδ0, hsub, h1, h2⟩ := common_line h hjet.1 hjet.2 (Or.inr rfl) hm
  refine ⟨δ, hδ0, hsub, h1, h2, ?_⟩
  refine matchesRotationToAllOrders_of_above h.band.label.isOpen h.band.label.smooth
    h.band.label.regular h.translation.action.generator_smooth (d := t₀ + δ)
    (by linarith) (fun t ht => hm t ⟨hsub ⟨by linarith [ht.1], ht.2⟩, ht.1⟩)

end CommonLine

end

open CommonLine JointBoozer in
public theorem FiniteOrderCommonLine.proof : FiniteOrderCommonLine := by
  intro V B p s I X M N Φ Z o e t₀ h below hjet
  obtain ⟨δ, hδ0, hsub, h1, h2⟩ := common_line h hjet.1 hjet.2 (Or.inl rfl) below
  refine ⟨δ, hδ0, hsub, h1, h2, ?_⟩
  refine matchesRotationToAllOrders_of_below h.band.label.isOpen h.band.label.smooth
    h.band.label.regular h.translation.action.generator_smooth (c := t₀ - δ)
    (by linarith) (fun t ht => below t ⟨hsub ⟨ht.1, by linarith [ht.2]⟩, ht.2⟩)

end QS
