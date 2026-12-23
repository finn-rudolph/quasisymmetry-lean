module

public import QS.Statements.VaryingFrontier
public import QS.Statements.JointBoozerAtlas
public import QS.Statements.RegularAngularAction
public import QS.Statements.PropagateRotation
public import QS.Statements.SymmetryOfMatch
import QS.Proofs.FrontierBand
import QS.Proofs.JointBoozerAtlas
import QS.Proofs.RegularAngularAction
import QS.Proofs.PropagateRotation
import QS.Proofs.SymmetryOfMatch

/-! The rotation match continues at a surface where the strength varies
(`statements/VaryingFrontier.md`). The implication from `JointBoozerAtlas`,
`RegularAngularAction`, `PropagateRotation` and `SymmetryOfMatch` is
`varyingFrontier_of`; `VaryingFrontier.proof` applies it to their proofs.

The strength at `t₀` differs at two lifted angles, so it differs there
on a band interval `E ∋ t₀` (continuity in the label). The core lemma `matches_of_varying`
works on any such `E` with a known band subinterval `D`; this covers both alternatives of
`known` without a label reversal.
1. Every leaf over `E` has a nonconstant profile: angular leaves on `{x ∈ V | s x ∈ E}`.
2. `JointBoozerAtlas` gives a primitive pair `(M', N')` common to the family `X` over `E`;
   `RegularAngularAction` gives an action `K` with `K = ε DX (N', M')` on every leaf over `E`
   (its `orientation` field).
3. At one known leaf `t₁ ∈ D`, `SymmetryOfMatch` makes the translation `Φ` the rotation, so
   the strength is invariant under `u ↦ u + v (N, M)`. As the profile of `(M', N')` is not
   constant there, `M' N = N' M`, and the coprime pairs agree up to a sign `η`
   (`coprime_pair_eq_or_neg`).
4. So `Z = (ε η) K` on the part over `E`; with the reversed action of `RegularAngularAction`
   if `ε η = -1`, the generator is `Z`. `PropagateRotation` on the part over `E` carries
   `Z = R` from `D` to all of `E`. -/

public section

namespace QS
namespace VaryingFrontier

open Set Filter Topology FrontierBand

/-- Two coprime pairs with a vanishing determinant agree up to a simultaneous sign. -/
theorem coprime_pair_eq_or_neg {M N M' N' : ℤ} (h : Nat.Coprime M.natAbs N.natAbs)
    (h' : Nat.Coprime M'.natAbs N'.natAbs) (hdet : M' * N = N' * M) :
    (M = M' ∧ N = N') ∨ (M = -M' ∧ N = -N') := by
  have g : Int.gcd M N = 1 := h
  have g' : Int.gcd M' N' = 1 := h'
  have gc : Int.gcd N M = 1 := by rw [Int.gcd_comm]; exact g
  have gc' : Int.gcd N' M' = 1 := by rw [Int.gcd_comm]; exact g'
  have h1 : M ∣ M' := Int.dvd_of_dvd_mul_left_of_gcd_one (by rw [hdet]; exact dvd_mul_left M N') g
  have h2 : M' ∣ M :=
    Int.dvd_of_dvd_mul_right_of_gcd_one (by rw [← hdet]; exact dvd_mul_right M' N) g'
  have h3 : N ∣ N' :=
    Int.dvd_of_dvd_mul_left_of_gcd_one (by rw [← hdet]; exact dvd_mul_left N M') gc
  have h4 : N' ∣ N :=
    Int.dvd_of_dvd_mul_right_of_gcd_one (by rw [hdet]; exact dvd_mul_right N' M) gc'
  have eM : M.natAbs = M'.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h1) (Int.natAbs_dvd_natAbs.mpr h2)
  have eN : N.natAbs = N'.natAbs :=
    Nat.dvd_antisymm (Int.natAbs_dvd_natAbs.mpr h3) (Int.natAbs_dvd_natAbs.mpr h4)
  rcases Int.natAbs_eq_natAbs_iff.mp eM with hM | hM <;>
    rcases Int.natAbs_eq_natAbs_iff.mp eN with hN | hN
  · exact Or.inl ⟨hM, hN⟩
  · rw [hM, hN] at hdet
    have h0 : M' * N' = 0 := by
      have h2 : 2 * (M' * N') = 0 := by linear_combination -hdet
      linarith
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inr ⟨by rw [hM, h0, neg_zero], hN⟩
    · exact Or.inl ⟨hM, by rw [hN, h0, neg_zero]⟩
  · rw [hM, hN] at hdet
    have h0 : M' * N' = 0 := by
      have h2 : 2 * (M' * N') = 0 := by linear_combination hdet
      linarith
    rcases mul_eq_zero.mp h0 with h0 | h0
    · exact Or.inl ⟨by rw [hM, h0, neg_zero], hN⟩
    · exact Or.inr ⟨hM, by rw [hN, h0, neg_zero]⟩
  · exact Or.inr ⟨hM, hN⟩

/-- On a band interval `E` of varying leaves, agreement of the translation generator with the
rotation on a band subinterval `D` of `E` extends to all of `E`. -/
theorem matches_of_varying (h01 : JointBoozerAtlas) (h02 : RegularAngularAction)
    (h35 : PropagateRotation) (hC : SymmetryOfMatch)
    {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ}
    {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3}
    (band : IsRegularBand V B p s I) (qs : ∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s)
    (tr : IsFamilyTranslation V B s I X M N Φ Z) (unit : ‖e‖ = 1)
    {E D : Set ℝ} (hE : IsBandInterval I E) (hD : IsBandInterval E D)
    (vary : ∀ t ∈ E, ∃ u u' : ℝ × ℝ, ‖B (X t u)‖ ≠ ‖B (X t u')‖)
    (known : MatchesRotationOn V s D Z o e) : MatchesRotationOn V s E Z o e := by
  have bandE : IsRegularBand {x ∈ V | s x ∈ E} B p s E := regularBand_sep band hE
  have famE : IsJointFamily {x ∈ V | s x ∈ E} B s E X := jointFamily_sep tr.family hE.1 subset_rfl
  have hEE : IsBandInterval E E := isBandInterval_self hE
  -- Every leaf over E has a nonconstant profile.
  have angles : HasAngularLeaves {x ∈ V | s x ∈ E} B s E := by
    intro t ht
    obtain ⟨Y, M', N', b, hY, hcop, -, hper, hb⟩ := qs t (hE.1 ht)
    obtain ⟨u, u', hne⟩ := vary t ht
    have hu : X t u ∈ range Y := by rw [hY.range_eq]; exact mem_leaf tr.family (hE.1 ht) u
    have hu' : X t u' ∈ range Y := by rw [hY.range_eq]; exact mem_leaf tr.family (hE.1 ht) u'
    obtain ⟨w, hw⟩ := hu
    obtain ⟨w', hw'⟩ := hu'
    refine ⟨Y, M', N', b, ?_, hcop, hper,
      ⟨(M' : ℝ) * w.1 - N' * w.2, (M' : ℝ) * w'.1 - N' * w'.2, ?_⟩, hb⟩
    · rw [leaf_sep ht]; exact hY
    · rw [← hb w, ← hb w', hw, hw']; exact hne
  -- Use the common primitive line of `JointBoozerAtlas` and the action of `RegularAngularAction`.
  obtain ⟨M', N', phase, -⟩ := (h01 _ B p s E bandE fun t ht => ⟨X t, famE.chart t ht⟩).2 angles
    E hEE X famE
  obtain ⟨Φ', K, Ψ, A, a, act, rev⟩ := h02 _ B p s E bandE angles
  -- Express the angular generator in the family.
  obtain ⟨ε, hε, horb⟩ := act.orientation E hEE X famE M' N' phase
  -- At a known leaf the strength is invariant under the translation by (N, M).
  obtain ⟨t₁, ht₁⟩ := hD.2.2.2
  have ht₁I : t₁ ∈ I := hE.1 (hD.1 ht₁)
  obtain ⟨sym, heq⟩ := hC V B p s I band X M N Φ Z tr o e unit D (isBandInterval_trans hE hD) known
  have hinv : ∀ (u : ℝ × ℝ) (v : ℝ),
      ‖B (X t₁ (u + v • ((1 : ℝ) • ((N : ℝ), (M : ℝ)))))‖ = ‖B (X t₁ u)‖ := by
    intro u v
    have hx : X t₁ u ∈ {x ∈ V | s x ∈ D} := by
      have h := mem_leaf tr.family ht₁I u
      refine ⟨h.1, ?_⟩
      rw [h.2]
      exact ht₁
    rw [← (tr.orbit t₁ ht₁I u).2 v, heq v hx, (sym v).2.1 _ hx, norm_rotateVector unit]
  obtain ⟨b, hcop', -, ⟨z₁, z₂, hz⟩, hform⟩ := phase t₁ (hD.1 ht₁)
  have hdet : (M' : ℝ) * N - N' * M = 0 := by
    by_contra hc
    apply hz
    have key : ∀ v : ℝ, b (v * ((M' : ℝ) * N - N' * M)) = b 0 := by
      intro v
      have h := hinv 0 v
      rw [hform, hform] at h
      have e1 : (M' : ℝ) * (0 + v • ((1 : ℝ) • ((N : ℝ), (M : ℝ)))).1 -
          (N' : ℝ) * (0 + v • ((1 : ℝ) • ((N : ℝ), (M : ℝ)))).2 =
          v * ((M' : ℝ) * N - N' * M) := by
        simp only [one_smul, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      have e2 : (M' : ℝ) * (0 : ℝ × ℝ).1 - (N' : ℝ) * (0 : ℝ × ℝ).2 = 0 := by simp
      rw [e1, e2] at h
      exact h
    calc b z₁ = b (z₁ / ((M' : ℝ) * N - N' * M) * ((M' : ℝ) * N - N' * M)) := by
          rw [div_mul_cancel₀ _ hc]
      _ = b 0 := key _
      _ = b (z₂ / ((M' : ℝ) * N - N' * M) * ((M' : ℝ) * N - N' * M)) := (key _).symm
      _ = b z₂ := by rw [div_mul_cancel₀ _ hc]
  have hdetZ : M' * N = N' * M := by
    have h : (M' : ℝ) * N = N' * M := sub_eq_zero.mp hdet
    exact_mod_cast h
  obtain ⟨η, hη, hk⟩ : ∃ η : ℝ, (η = 1 ∨ η = -1) ∧
      ((N : ℝ), (M : ℝ)) = η • ((N' : ℝ), (M' : ℝ)) := by
    rcases coprime_pair_eq_or_neg tr.coprime hcop' hdetZ with ⟨hM, hN⟩ | ⟨hM, hN⟩
    · exact ⟨1, Or.inl rfl, by rw [hM, hN, one_smul]⟩
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hM, hN, Prod.smul_mk]
      push_cast
      simp
  -- Z = (ε η) K on the part over E.
  have hZK : ∀ x ∈ {x ∈ V | s x ∈ E}, Z x = (ε * η) • K x := by
    intro x hx
    have hx' : x ∈ range (X (s x)) := by
      rw [(famE.chart (s x) hx.2).range_eq]
      exact ⟨hx, rfl⟩
    obtain ⟨u, hu⟩ := hx'
    rw [← hu, (tr.orbit (s x) (hE.1 hx.2) u).1, (horb (s x) hx.2 u).1, hk]
    simp only [map_smul, smul_smul]
    congr 1
    rcases hε with rfl | rfl <;> ring
  have hact : ∃ (Φ'' : ℝ → E3 → E3) (K'' : E3 → E3) (Ψ'' : E3 → ℝ) (A'' a'' : ℝ → ℝ),
      IsRegularAngularAction {x ∈ V | s x ∈ E} B s E Φ'' K'' Ψ'' A'' a'' ∧
        EqOn K'' Z {x ∈ V | s x ∈ E} := by
    have hσ : ε * η = 1 ∨ ε * η = -1 := by
      rcases hε with rfl | rfl <;> rcases hη with rfl | rfl <;> norm_num
    rcases hσ with h1 | h1
    · exact ⟨Φ', K, Ψ, A, a, act, fun x hx => by rw [hZK x hx, h1, one_smul]⟩
    · exact ⟨_, _, _, _, _, rev 0, fun x hx => by rw [hZK x hx, h1, neg_one_smul]; rfl⟩
  obtain ⟨Φ'', K'', Ψ'', A'', a'', act'', hK''⟩ := hact
  -- Apply `PropagateRotation` over E.
  have mD : MatchesRotationOn {x ∈ V | s x ∈ E} s D K'' o e := by
    intro t ht x hx
    rw [hK'' hx.1]
    exact known t ht (by rw [← leaf_sep (hD.1 ht)]; exact hx)
  obtain ⟨mE, -⟩ := h35 _ B p s E bandE angles Φ'' K'' Ψ'' A'' a'' act'' o e unit D hD mD
  intro t ht x hx
  have hx' : x ∈ leaf {x ∈ V | s x ∈ E} s t := by rw [leaf_sep ht]; exact hx
  rw [← hK'' hx'.1]
  exact mE t ht hx'

/-- If the strength varies on the leaf at `t₀`, it varies on every leaf of an open interval about
`t₀`. -/
theorem exists_varying_interval {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {X : ℝ → ℝ × ℝ → E3} {t₀ : ℝ} (band : IsRegularBand V B p s I)
    (fam : IsJointFamily V B s I X) (ht₀ : t₀ ∈ I) (hjet : ¬ HasFluxStrengthJet B X t₀ 0) :
    ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ I ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∃ u u' : ℝ × ℝ, ‖B (X t u)‖ ≠ ‖B (X t u')‖ := by
  have h0 : ∃ u u' : ℝ × ℝ, ‖B (X t₀ u)‖ ≠ ‖B (X t₀ u')‖ := by
    by_contra hcon
    push Not at hcon
    apply hjet
    intro j hj u u'
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    simp only [iteratedDeriv_zero, strengthSq]
    rw [hcon u u']
  obtain ⟨u, u', hne⟩ := h0
  have hI : I ∈ 𝓝 t₀ := band.label.interval_open.mem_nhds ht₀
  have hc : ContinuousAt (fun t => ‖B (X t u)‖ - ‖B (X t u')‖) t₀ :=
    ((continuousOn_norm_field band fam u).sub (continuousOn_norm_field band fam u')).continuousAt hI
  have hev : ∀ᶠ t in 𝓝 t₀, t ∈ I ∧ ‖B (X t u)‖ ≠ ‖B (X t u')‖ := by
    filter_upwards [hc.eventually_ne (sub_ne_zero.mpr hne), hI] with t h1 h2
    exact ⟨h2, sub_ne_zero.mp h1⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  have hmem : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), dist t t₀ < δ := fun t ht => by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  exact ⟨δ, hδ, fun t ht => (hball (hmem t ht)).1, fun t ht => ⟨u, u', (hball (hmem t ht)).2⟩⟩

/-- `VaryingFrontier` from `JointBoozerAtlas`, `RegularAngularAction`, `PropagateRotation` and
`SymmetryOfMatch`. -/
theorem varyingFrontier_of (h01 : JointBoozerAtlas) (h02 : RegularAngularAction)
    (h35 : PropagateRotation) (hC : SymmetryOfMatch) : VaryingFrontier := by
  intro V B p s I X M N Φ Z o e t₀ fs hjet
  obtain ⟨δ, hδ, hsub, vary⟩ :=
    exists_varying_interval fs.band fs.translation.family fs.mem hjet
  have hE : IsBandInterval I (Ioo (t₀ - δ) (t₀ + δ)) :=
    ⟨hsub, isOpen_Ioo, ordConnected_Ioo, ⟨t₀, by linarith, by linarith⟩⟩
  refine ⟨Ioo (t₀ - δ) (t₀ + δ), hE, ⟨by linarith, by linarith⟩, ?_⟩
  rcases fs.known with hk | hk
  · have hD : IsBandInterval (Ioo (t₀ - δ) (t₀ + δ)) (Ioo (t₀ - δ) (t₀ + δ) ∩ Iio t₀) :=
      isBandInterval_inter hE isOpen_Iio ordConnected_Iio
        ⟨t₀ - δ / 2, ⟨by linarith, by linarith⟩, show t₀ - δ / 2 < t₀ by linarith⟩
    exact matches_of_varying h01 h02 h35 hC fs.band fs.quasisymmetric fs.translation fs.unit hE
      hD vary fun t ht => hk t ⟨hsub ht.1, ht.2⟩
  · have hD : IsBandInterval (Ioo (t₀ - δ) (t₀ + δ)) (Ioo (t₀ - δ) (t₀ + δ) ∩ Ioi t₀) :=
      isBandInterval_inter hE isOpen_Ioi ordConnected_Ioi
        ⟨t₀ + δ / 2, ⟨by linarith, by linarith⟩, show t₀ < t₀ + δ / 2 by linarith⟩
    exact matches_of_varying h01 h02 h35 hC fs.band fs.quasisymmetric fs.translation fs.unit hE
      hD vary fun t ht => hk t ⟨hsub ht.1, ht.2⟩

end VaryingFrontier
end QS

public theorem QS.VaryingFrontier.proof : QS.VaryingFrontier :=
  QS.VaryingFrontier.varyingFrontier_of QS.JointBoozerAtlas.proof QS.RegularAngularAction.proof
    QS.PropagateRotation.proof QS.SymmetryOfMatch.proof
