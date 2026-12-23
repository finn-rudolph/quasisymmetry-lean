module

public import QS.Defs.FamilyTranslation
import QS.Statements.FamilyTranslation
import QS.Statements.TranslationDefect
import QS.Proofs.FamilyTranslation
import QS.Proofs.TranslationDefect
public import QS.Proofs.JointBoozerPhase
import QS.Proofs.JointBoozerFamily
import QS.Lib.Vector3
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Set.OrdConnected

/-! On a band interval `E` where the family translation preserves the strength, the translation
generator is a regular angular action of the band over `E` (`IsRegularAngularAction`), with
`A` and `w` from `FamilyTranslation` and `Ψ = ∫ w ∘ s`.

* `action`, `label_invariant`, `tangent`, `pairing`: restriction of `FamilyTranslation`.
* `strength_invariant`: the hypothesis; `strength_deriv` its derivative, so `σ = 0`.
* `field_invariant`, `volume_invariant`: the derivative and determinant formulas in
  `FamilyTranslation` with `F ∘ Φ_v = F`.
* `commute`, `solenoidal`: `TranslationDefect` with `σ = 0`.
* `primitive`, `radial`, `speed`: `Ψ = ψ ∘ s`, `ψ' = w`, and `B × Z = w ∇s` (the profile
  identities in `FamilyTranslation`).
* `decomposition`: `F Z = ⟨B, Z⟩ B + (B × Z) × B`.
* `orbit` (`leaf_sign`): a joint chart `X'` of a leaf is `X_t ∘ (L · + d)`
  (`JointBoozerAtlas`); the translation is the shift by the integral primitive vector
  `L⁻¹ (N, M)`; invariance of the nonconstant profile forces it parallel to `(N', M')`, hence
  `± (N', M')`.
* `orientation`: the sign is `⟨Z, ∂X(N,M)⟩ / |∂X(N,M)|²` at the angle origin, continuous and
  `±1`-valued on the connected interval (`eq_of_int_valued`).

No leaf hypothesis is needed at an isodynamic leaf: a leaf without primitive representation
makes `orbit` vacuous there. `FiniteOrderFrontier` uses this with `E = (t₀ - δ, t₀ + δ)` from
`FiniteOrderCommonLine`. -/

namespace QS

open scoped ContDiff

public section

namespace TranslationAction

open Filter Topology Set JointBoozer

theorem gradient_comp {ψ : ℝ → ℝ} {s : E3 → ℝ} {x : E3} {c : ℝ}
    (hψ : HasDerivAt ψ c (s x)) (hs : DifferentiableAt ℝ s x) :
    gradient (fun y => ψ (s y)) x = c • gradient s x := by
  have hc : HasFDerivAt (fun y => ψ (s y)) (c • fderiv ℝ s x) x :=
    hψ.comp_hasFDerivAt x hs.hasFDerivAt
  apply ext_inner_right ℝ
  intro w
  rw [← fderiv_eq_inner_gradient, hc.fderiv, real_inner_smul_left, ← fderiv_eq_inner_gradient]
  simp

/-- The translation on a leaf is `± (N', M')` in any joint chart with primitive phase
`(M', N')`, once it preserves the strength there. -/
theorem leaf_sign {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ} {Y X' : ℝ × ℝ → E3}
    {Φ : ℝ → E3 → E3} {Z : E3 → E3} {M N M' N' : ℤ} {b : ℝ → ℝ}
    (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    (hY : IsJointChart (leaf V s t) B s Y) (hX' : IsJointChart (leaf V s t) B s X')
    (hMN : Nat.Coprime M.natAbs N.natAbs)
    (horb : ∀ (u : ℝ × ℝ) (v : ℝ), Φ v (Y u) = Y (u + v • ((N : ℝ), (M : ℝ))))
    (hvel : ∀ x ∈ leaf V s t, HasDerivAt (fun w => Φ w x) (Z x) 0)
    (hinv : ∀ (u : ℝ × ℝ) (v : ℝ), ‖B (Φ v (Y u))‖ = ‖B (Y u)‖)
    (hph : HasPrimitivePhase B X' M' N' b) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ Z X' M' N' ε := by
  obtain ⟨L, hL, d, hd⟩ := leaf_change hF hcpt hY hX'
  have hdet : L.det = L 0 0 * L 1 1 - L 0 1 * L 1 0 := Matrix.det_fin_two L
  have hD2 : L.det * L.det = 1 := by
    rcases Int.isUnit_iff.1 hL with h | h <;> rw [h] <;> norm_num
  obtain ⟨κ₁, hκ₁⟩ : ∃ k : ℤ, k = L.det * (L 1 1 * N - L 0 1 * M) := ⟨_, rfl⟩
  obtain ⟨κ₂, hκ₂⟩ : ∃ k : ℤ, k = L.det * (L 0 0 * M - L 1 0 * N) := ⟨_, rfl⟩
  have e1 : L 0 0 * κ₁ + L 0 1 * κ₂ = N := by
    rw [hκ₁, hκ₂]; linear_combination (-(L.det * N)) * hdet + N * hD2
  have e2 : L 1 0 * κ₁ + L 1 1 * κ₂ = M := by
    rw [hκ₁, hκ₂]; linear_combination (-(L.det * M)) * hdet + M * hD2
  have e1' : (L 0 0 : ℝ) * κ₁ + (L 0 1 : ℝ) * κ₂ = N := by exact_mod_cast e1
  have e2' : (L 1 0 : ℝ) * κ₁ + (L 1 1 : ℝ) * κ₂ = M := by exact_mod_cast e2
  -- the translation is the shift by L⁻¹ (N, M) in X'
  have hshift : ∀ (u : ℝ × ℝ) (v : ℝ), X' (u + v • ((κ₁ : ℝ), (κ₂ : ℝ))) = Φ v (X' u) := by
    intro u v
    rw [hd, hd, horb]
    congr 1
    refine Prod.ext ?_ ?_
    · simp only [changeAngles, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linear_combination v * e1'
    · simp only [changeAngles, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul]
      linear_combination v * e2'
  -- the profile is invariant along the shift
  have hb : ∀ (u : ℝ × ℝ) (v : ℝ),
      b (M' * (u.1 + v * κ₁) - N' * (u.2 + v * κ₂)) = b (M' * u.1 - N' * u.2) := by
    intro u v
    have h1 := hph.2.2.2 (u + v • ((κ₁ : ℝ), (κ₂ : ℝ)))
    rw [hshift, hd u, hinv, ← hd u, hph.2.2.2 u] at h1
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1
    exact h1.symm
  have hc : (M' : ℝ) * κ₁ - N' * κ₂ = 0 := by
    by_contra hc
    obtain ⟨x, y, hxy⟩ := isCoprime_of_coprime hph.1
    have hxy' : (x : ℝ) * M' + y * N' = 1 := by exact_mod_cast hxy
    have hz : ∀ z v : ℝ, b (z + v * (M' * κ₁ - N' * κ₂)) = b z := by
      intro z v
      have h1 := hb (z * x, -(z * y)) v
      have e : (M' : ℝ) * (z * x + v * κ₁) - N' * (-(z * y) + v * κ₂) =
          z + v * (M' * κ₁ - N' * κ₂) := by linear_combination z * hxy'
      have e' : (M' : ℝ) * (z * x) - N' * (-(z * y)) = z := by linear_combination z * hxy'
      dsimp only at h1
      rw [e, e'] at h1
      exact h1
    obtain ⟨a, a', hne⟩ := hph.2.2.1
    apply hne
    have h2 := hz a ((a' - a) / (M' * κ₁ - N' * κ₂))
    rw [div_mul_cancel₀ _ hc, add_sub_cancel] at h2
    exact h2.symm
  have hcZ : N' * κ₂ = M' * κ₁ := by
    have : ((M' * κ₁ - N' * κ₂ : ℤ) : ℝ) = 0 := by push_cast; exact hc
    have h0 : M' * κ₁ - N' * κ₂ = 0 := by exact_mod_cast this
    linarith
  have hκcop : IsCoprime κ₁ κ₂ := by
    obtain ⟨x, y, hxy⟩ := (isCoprime_of_coprime hMN).symm
    exact ⟨x * L 0 0 + y * L 1 0, x * L 0 1 + y * L 1 1, by
      linear_combination x * e1 + y * e2 + hxy⟩
  have hNM' : IsCoprime N' M' := (isCoprime_of_coprime hph.1).symm
  have key : ∀ ε : ℝ, ((κ₁ : ℝ), (κ₂ : ℝ)) = ε • ((N' : ℝ), (M' : ℝ)) →
      HasAngularOrbit Φ Z X' M' N' ε := by
    intro ε hε
    show ∀ u : ℝ × ℝ, Z (X' u) = fderiv ℝ X' u (ε • ((N' : ℝ), (M' : ℝ))) ∧
      ∀ v : ℝ, Φ v (X' u) = X' (u + v • ε • ((N' : ℝ), (M' : ℝ)))
    intro u
    have hsh : ∀ v : ℝ, Φ v (X' u) = X' (u + v • ε • ((N' : ℝ), (M' : ℝ))) := fun v => by
      rw [← hε, hshift]
    refine ⟨?_, hsh⟩
    have h1 := hvel (X' u) (chart_mem hX' u)
    have hl : HasDerivAt (fun v : ℝ => u + v • ε • ((N' : ℝ), (M' : ℝ)))
        (ε • ((N' : ℝ), (M' : ℝ))) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (ε • ((N' : ℝ), (M' : ℝ)))).const_add u
    have h2 : HasDerivAt (X' ∘ fun v : ℝ => u + v • ε • ((N' : ℝ), (M' : ℝ)))
        (fderiv ℝ X' u (ε • ((N' : ℝ), (M' : ℝ)))) 0 :=
      ((chart_differentiable hX') u).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    have hfun : (fun v => Φ v (X' u)) = X' ∘ fun v : ℝ => u + v • ε • ((N' : ℝ), (M' : ℝ)) :=
      funext hsh
    rw [hfun] at h1
    exact h1.unique h2
  rcases pair_of_parallel hNM' hκcop hcZ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨1, Or.inl rfl, key 1 (by rw [h1, h2, one_smul])⟩
  · refine ⟨-1, Or.inr rfl, key (-1) ?_⟩
    rw [h1, h2]
    ext <;> simp

end TranslationAction

end

open TranslationAction JointBoozer in
/-- On a band interval where the translation preserves the strength, its
generator is a regular angular action of the band over that interval. -/
public theorem TranslationAction.regularAngularAction {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ}
    {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}
    (hband : IsRegularBand V B p s I) (hT : IsFamilyTranslation V B s I X M N Φ Z)
    {E : Set ℝ} (hE : IsBandInterval I E)
    (hinv : ∀ x ∈ V, s x ∈ E → ∀ v : ℝ, strengthSq B (Φ v x) = strengthSq B x) :
    ∃ (Ψ : E3 → ℝ) (A w : ℝ → ℝ),
      IsRegularAngularAction {x ∈ V | s x ∈ E} B s E Φ Z Ψ A w := by
  obtain ⟨-, hpart⟩ := FamilyTranslation.proof V B p s I hband X hT.family M N hT.coprime
  obtain ⟨h2, A, w, hA, hw, h3, hpos⟩ := hpart Φ Z hT
  obtain ⟨hbr, -⟩ := TranslationDefect.proof V B p s I hband X M N Φ Z hT
  have hV := hband.label.isOpen
  have hF := frameHyp_of_band hband
  have hX := hT.family
  have hFne : ∀ x ∈ V, strengthSq B x ≠ 0 := fun x hx =>
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hband.equilibrium.nonzero x hx))
  have hFd : ∀ x ∈ V, DifferentiableAt ℝ (strengthSq B) x := fun x hx =>
    ((hband.equilibrium.field_smooth.contDiffAt (hV.mem_nhds hx)).norm_sq ℝ).differentiableAt
      (by simp)
  have hsd : ∀ x ∈ V, DifferentiableAt ℝ s x := fun x hx =>
    (hband.label.smooth.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hleaf : ∀ t ∈ E, leaf {x ∈ V | s x ∈ E} s t = leaf V s t := by
    intro t ht
    ext x
    constructor
    · rintro ⟨⟨hx, -⟩, hxt⟩; exact ⟨hx, hxt⟩
    · rintro ⟨hx, hxt⟩; exact ⟨⟨hx, hxt ▸ ht⟩, hxt⟩
  have hmaps : ∀ x ∈ {x ∈ V | s x ∈ E}, ∀ v : ℝ, Φ v x ∈ {x ∈ V | s x ∈ E} := by
    intro x hx v
    have h1 : Φ v x ∈ V := by
      have := Set.mem_image_of_mem (Φ v) hx.1
      rwa [hT.action.image_eq v] at this
    exact ⟨h1, by rw [(h2 x hx.1 v).1]; exact hx.2⟩
  have hvel : ∀ x ∈ V, HasDerivAt (fun w => Φ w x) (Z x) 0 := fun x hx => by
    have h1 := hT.action.velocity x hx 0
    rwa [hT.action.zero x hx] at h1
  have hsder : ∀ x ∈ {x ∈ V | s x ∈ E}, fderiv ℝ (strengthSq B) x (Z x) = 0 := by
    intro x hx
    have hg : HasFDerivAt (strengthSq B) (fderiv ℝ (strengthSq B) x) x := (hFd x hx.1).hasFDerivAt
    have h3' := hg.comp_hasDerivAt_of_eq 0 (hvel x hx.1) (hT.action.zero x hx.1).symm
    have hfun : (strengthSq B ∘ fun w => Φ w x) = fun _ => strengthSq B x :=
      funext fun w => hinv x hx.1 hx.2 w
    rw [hfun] at h3'
    exact h3'.unique (hasDerivAt_const 0 _)
  have hσ : ∀ x ∈ {x ∈ V | s x ∈ E}, translationSigma B Z x = 0 := by
    intro x hx
    unfold translationSigma
    rw [((hFd x hx.1).hasFDerivAt.log (hFne x hx.1)).fderiv, smul_apply,
      hsder x hx, smul_zero]
  -- the radial primitive
  obtain ⟨t₁, ht₁⟩ := hE.2.2.2
  have hwc : ContinuousOn w E := (hw.mono hE.1).continuousOn
  have hψd : ∀ t ∈ E, HasDerivAt (fun r => ∫ τ in t₁..r, w τ) (w t) t := fun t ht =>
    intervalIntegral.integral_hasDerivAt_right
      ((hwc.mono (hE.2.2.1.uIcc_subset ht₁ ht)).intervalIntegrable)
      (hwc.stronglyMeasurableAtFilter hE.2.1 t ht) (hwc.continuousAt (hE.2.1.mem_nhds ht))
  have hψs : ContDiffOn ℝ ∞ (fun r => ∫ τ in t₁..r, w τ) E := by
    rw [contDiffOn_infty_iff_deriv_of_isOpen hE.2.1]
    exact ⟨fun t ht => (hψd t ht).differentiableAt.differentiableWithinAt,
      (hw.mono hE.1).congr fun t ht => (hψd t ht).deriv⟩
  have hgrad : ∀ x ∈ {x ∈ V | s x ∈ E},
      gradient (fun y => (fun r => ∫ τ in t₁..r, w τ) (s y)) x = w (s x) • gradient s x :=
    fun x hx => gradient_comp (hψd (s x) hx.2) (hsd x hx.1)
  -- the sign of the translation on a leaf
  have hsign : ∀ t ∈ E, ∀ (X' : ℝ × ℝ → E3) (M' N' : ℤ) (b : ℝ → ℝ),
      IsJointChart (leaf V s t) B s X' → HasPrimitivePhase B X' M' N' b →
        ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ Z X' M' N' ε := by
    intro t ht X' M' N' b hX' hph
    have htI := hE.1 ht
    refine leaf_sign hF (hband.label.compact t htI) (hX.chart t htI) hX' hT.coprime
      (fun u v => ?_) (fun x hx => hvel x hx.1) (fun u v => ?_) hph
    · have := ((hT.orbit t htI) u).2 v
      simpa using this
    · have hx := chart_mem (hX.chart t htI) u
      have := hinv _ hx.1 (by rw [hx.2]; exact ht) v
      unfold strengthSq at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this
  refine ⟨fun y => (fun r => ∫ τ in t₁..r, w τ) (s y), A, w, ?_⟩
  exact {
    action := {
      smooth := hT.action.smooth.mono (Set.prod_mono subset_rfl fun x hx => hx.1)
      generator_smooth := hT.action.generator_smooth.mono fun x hx => hx.1
      nonzero := fun x hx => hT.action.nonzero x hx.1
      image_eq := fun v => by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact hmaps x hx v
        · intro hy
          refine ⟨Φ (-v) y, hmaps y hy (-v), ?_⟩
          rw [← hT.action.add y hy.1 v (-v), add_neg_cancel, hT.action.zero y hy.1]
      zero := fun x hx => hT.action.zero x hx.1
      add := fun x hx v w => hT.action.add x hx.1 v w
      free := fun x hx v => hT.action.free x hx.1 v
      velocity := fun x hx v => hT.action.velocity x hx.1 v }
    orbit := fun t ht X' M' N' b hrep => by
      rw [hleaf t ht] at hrep
      exact hsign t ht X' M' N' b hrep.1 hrep.2
    orientation := fun D hD X'' hX'' M'' N'' hfam => by
      have hchart : ∀ t ∈ D, IsJointChart (leaf V s t) B s (X'' t) := fun t ht => by
        rw [← hleaf t (hD.1 ht)]; exact hX''.chart t ht
      have hs : ∀ t ∈ D, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ HasAngularOrbit Φ Z (X'' t) M'' N'' ε :=
        fun t ht => by
          obtain ⟨b, hb⟩ := hfam t ht
          exact hsign t (hD.1 ht) (X'' t) M'' N'' b (hchart t ht) hb
      have hv0 : ((N'' : ℝ), (M'' : ℝ)) ≠ 0 := by
        obtain ⟨t₂, ht₂⟩ := hD.2.2.2
        obtain ⟨b, hb⟩ := hfam t₂ ht₂
        intro h0
        have hN : (N'' : ℝ) = 0 := congrArg Prod.fst h0
        have hM : (M'' : ℝ) = 0 := congrArg Prod.snd h0
        have hN' : N'' = 0 := by exact_mod_cast hN
        have hM' : M'' = 0 := by exact_mod_cast hM
        have := hb.1
        rw [hN', hM'] at this
        simp at this
      have hfne : ∀ t ∈ D, fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ)) ≠ 0 := fun t ht h0 =>
        hv0 ((hchart t ht).immersion 0 (h0.trans (map_zero _).symm))
      have hgeq : ∀ t ∈ D, ∀ ε : ℝ, HasAngularOrbit Φ Z (X'' t) M'' N'' ε →
          inner ℝ (Z (X'' t 0)) (fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ))) /
            ‖fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ))‖ ^ 2 = ε := by
        intro t ht ε ho
        have hZ : Z (X'' t 0) = fderiv ℝ (X'' t) 0 (ε • ((N'' : ℝ), (M'' : ℝ))) := (ho 0).1
        rw [hZ, map_smul, real_inner_smul_left, real_inner_self_eq_norm_sq, mul_div_assoc,
          div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hfne t ht))), mul_one]
      have hfc : ContinuousOn (fun t => fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ))) D :=
        continuousOn_fderiv_slice hD.2.1 hX'' 0 _
      have hZc : ContinuousOn (fun t => Z (X'' t 0)) D :=
        (hT.action.generator_smooth.continuousOn.mono (fun x hx => hx.1 :
          {x ∈ V | s x ∈ E} ⊆ V)).comp (continuousOn_base hX'' 0)
          (fun t ht => (chart_mem (hX''.chart t ht) 0).1)
      have hgc : ContinuousOn (fun t => inner ℝ (Z (X'' t 0))
          (fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ))) /
            ‖fderiv ℝ (X'' t) 0 ((N'' : ℝ), (M'' : ℝ))‖ ^ 2) D :=
        (hZc.inner hfc).div (hfc.norm.pow 2)
          (fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.2 (hfne t ht)))
      obtain ⟨t₂, ht₂⟩ := hD.2.2.2
      obtain ⟨ε₂, hε₂, ho₂⟩ := hs t₂ ht₂
      refine ⟨ε₂, hε₂, fun t ht => ?_⟩
      obtain ⟨ε, hε, ho⟩ := hs t ht
      have hconst := eq_of_int_valued hD.2.1 hD.2.2.1.isPreconnected hgc (fun r hr => by
        obtain ⟨ε', hε', ho'⟩ := hs r hr
        rw [hgeq r hr ε' ho']
        rcases hε' with rfl | rfl
        · exact ⟨1, by norm_num⟩
        · exact ⟨-1, by norm_num⟩) ht₂ ht
      rw [hgeq t ht ε ho, hgeq t₂ ht₂ ε₂ ho₂] at hconst
      rw [← hconst]
      exact ho
    label_invariant := fun x hx v => (h2 x hx.1 v).1
    strength_invariant := fun x hx v => hinv x hx.1 hx.2 v
    field_invariant := fun x hx v => by
      have hY := (h2 x hx.1 v).2.2.1
      beta_reduce at hY
      rw [map_smul, hinv x hx.1 hx.2 v] at hY
      exact smul_right_injective E3 (inv_ne_zero (hFne x hx.1)) hY
    volume_invariant := fun x hx v => by
      rw [(h2 x hx.1 v).2.2.2, hinv x hx.1 hx.2 v, div_self (hFne x hx.1)]
    tangent := fun x hx => (h2 x hx.1 0).2.1
    strength_deriv := hsder
    commute := fun x hx => by rw [(hbr x hx.1).1, hσ x hx, zero_smul]
    solenoidal := fun x hx => by rw [(hbr x hx.1).2, hσ x hx, neg_zero]
    pairing_smooth := hA.mono hE.1
    speed_smooth := hw.mono hE.1
    no_common_zero := fun t ht => by
      by_contra hc
      push Not at hc
      have := hpos t (hE.1 ht)
      rw [hc.1, hc.2] at this
      norm_num at this
    primitive := {
      smooth := hψs.comp (hband.label.smooth.mono fun x hx => hx.1) fun x hx => hx.2
      gradient_eq := fun x hx => by rw [hgrad x hx, ← (h3 x hx.1).2] }
    radial := ⟨_, hψs, hψd, fun x _ => rfl⟩
    pairing := fun x hx => (h3 x hx.1).1
    speed := hgrad
    decomposition := fun x hx => by
      have hc := cross_cross_eq_left (B x) (Z x) (B x)
      have hAZ : inner ℝ (Z x) (B x) = A (s x) := by
        rw [real_inner_comm]; exact (h3 x hx.1).1
      rw [(h3 x hx.1).2, cross_smul_left, real_inner_self_eq_norm_sq, hAZ] at hc
      unfold strengthSq
      rw [hc]
      abel }

end QS
