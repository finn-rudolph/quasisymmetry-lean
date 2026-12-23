module

public import QS.Proofs.JointBoozerPhase
public import QS.Proofs.JointBoozerCompose
public import QS.Proofs.JointBoozerFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The action vector of a primitive representation, for `RegularAngularAction`
(`statements/RegularAngularAction.md`, "Angular description and orientation").

For a primitive representation `(X, M, N, b)` of a compact regular leaf, the tangent vector
`DX(u)(N, M)` at `X u` depends only on the point (`fderiv_eq_of_eq`). Up to one sign for the
whole leaf, it does not depend on the representation (`actionVector_change`). The proof
combines `leaf_change`, `phase_change_pair`, `phase_unique` and the identity
`L (N', M') = det L · (N, M)` for the transformed pair. `angular_description_transfer` moves a
whole angular description (`K(X u) = DX(u) k`, `Φ_v(X u) = X(u + v k)`, `k = ε (N, M)`) from
one primitive representation of the leaf to any other one, as needed for
`RegularAngularAction` and its witness. `contDiffOn_orbit`: orbits that are straight lines in
the charts of a joint family form a smooth map, via the smooth local inverse of
`(t, u) ↦ X_t u` (`levelMap_of_family`, `LevelMap.exists_local_inverse`). -/

@[expose] public section

namespace QS.JointBoozer

open scoped ContDiff Topology
open Filter

variable {V : Set E3} {B : E3 → E3} {s : E3 → ℝ} {t : ℝ}

/-- The differential of a joint chart at `u` depends only on the point `X u`. -/
theorem fderiv_eq_of_eq (hF : FrameHyp V B s) {X : ℝ × ℝ → E3}
    (hX : IsJointChart (leaf V s t) B s X) {u u' : ℝ × ℝ} (h : X u = X u') (w : ℝ × ℝ) :
    fderiv ℝ X u w = fderiv ℝ X u' w := by
  rw [chart_fderiv hF hX (chart_rows hX).1 (chart_rows hX).2,
    chart_fderiv hF hX (chart_rows hX).1 (chart_rows hX).2, h]

/-- The action vector `DX(u)(N, M)` of a primitive representation is independent of the
representation up to one sign on the leaf. -/
theorem actionVector_change (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    {X Y : ℝ × ℝ → E3} {M N M' N' : ℤ} {b b' : ℝ → ℝ}
    (hX : IsPrimitiveRepresentation (leaf V s t) B s X M N b)
    (hY : IsPrimitiveRepresentation (leaf V s t) B s Y M' N' b') :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u v : ℝ × ℝ, X u = Y v →
      fderiv ℝ Y v ((N' : ℝ), (M' : ℝ)) = ε • fderiv ℝ X u ((N : ℝ), (M : ℝ)) := by
  obtain ⟨L, hL, d, hYd⟩ := leaf_change hF hcpt hX.1 hY.1
  have hpm := phase_unique (phase_change_pair hX.2 hL hYd) hY.2
  have hdet : L.det = L 0 0 * L 1 1 - L 0 1 * L 1 0 := Matrix.det_fin_two L
  -- the sign: `σ = ±1` from the phase, times `det L = ±1`
  obtain ⟨σ, hσ, hM', hN'⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      M' = σ * (M * L 0 0 - N * L 1 0) ∧ N' = σ * (N * L 1 1 - M * L 0 1) := by
    rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, Or.inl rfl, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring, by rw [h2]; ring⟩
  have hLu : L.det = 1 ∨ L.det = -1 := Int.isUnit_iff.1 hL
  refine ⟨((σ * L.det : ℤ) : ℝ), ?_, fun u v huv => ?_⟩
  · rcases hσ with rfl | rfl <;> rcases hLu with h | h <;> rw [h] <;> norm_num
  have hYfun : Y = fun u => X (changeAngles L d u) := funext hYd
  have hXd := chart_differentiable hX.1
  rw [hYfun, fderiv_comp_changeAngles hXd L d v,
    fderiv_eq_of_eq hF hX.1 (show X (changeAngles L d v) = X u by rw [← hYd, huv]), ← map_smul]
  congr 1
  rw [hM', hN', hdet]
  ext <;> simp <;> ring

/-- Linear part of an affine change of angles. -/
theorem changeAngles_add (L : Matrix (Fin 2) (Fin 2) ℤ) (d u w : ℝ × ℝ) :
    changeAngles L d (u + w) = changeAngles L d u +
      ((L 0 0 : ℝ) * w.1 + L 0 1 * w.2, (L 1 0 : ℝ) * w.1 + L 1 1 * w.2) := by
  simp only [changeAngles, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
  ext <;> simp only <;> ring

/-- Translating two angle points with the same image by the same vector keeps the images
equal. -/
theorem chart_eq_add {S : Set E3} {X : ℝ × ℝ → E3} (hX : IsJointChart S B s X) {u u' : ℝ × ℝ}
    (h : X u = X u') (w : ℝ × ℝ) : X (u + w) = X (u' + w) := by
  rw [hX.fibers] at h ⊢
  obtain ⟨⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩ := h
  exact ⟨⟨k₁, by simp only [Prod.fst_add]; linarith⟩, ⟨k₂, by simp only [Prod.snd_add]; linarith⟩⟩

/-- The angular description of an action (generator `K = DX(u) k` and orbits
`Φ_v(X u) = X(u + v k)` with `k = ε (N, M)`) transfers from one primitive representation of a
compact regular leaf to every other one, with a new sign. -/
theorem angular_description_transfer (hF : FrameHyp V B s) (hcpt : IsCompact (leaf V s t))
    {X₀ X : ℝ × ℝ → E3} {M₀ N₀ M N : ℤ} {b₀ b : ℝ → ℝ}
    (hX₀ : IsPrimitiveRepresentation (leaf V s t) B s X₀ M₀ N₀ b₀)
    (hX : IsPrimitiveRepresentation (leaf V s t) B s X M N b)
    {K : E3 → E3} {Φ : ℝ → E3 → E3} {ε₀ : ℝ} (hε₀ : ε₀ = 1 ∨ ε₀ = -1)
    (hK : ∀ u, K (X₀ u) = fderiv ℝ X₀ u (ε₀ • ((N₀ : ℝ), (M₀ : ℝ))))
    (hΦ : ∀ u : ℝ × ℝ, ∀ v : ℝ, Φ v (X₀ u) = X₀ (u + v • ε₀ • ((N₀ : ℝ), (M₀ : ℝ)))) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ (∀ u, K (X u) = fderiv ℝ X u (ε • ((N : ℝ), (M : ℝ)))) ∧
      ∀ u : ℝ × ℝ, ∀ v : ℝ, Φ v (X u) = X (u + v • ε • ((N : ℝ), (M : ℝ))) := by
  obtain ⟨L, hL, d, hXd⟩ := leaf_change hF hcpt hX.1 hX₀.1
  have hpm := phase_unique (phase_change_pair hX.2 hL hXd) hX₀.2
  have hdet : L.det = L 0 0 * L 1 1 - L 0 1 * L 1 0 := Matrix.det_fin_two L
  obtain ⟨σ, hσ, hM₀, hN₀⟩ : ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧
      M₀ = σ * (M * L 0 0 - N * L 1 0) ∧ N₀ = σ * (N * L 1 1 - M * L 0 1) := by
    rcases hpm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, Or.inl rfl, by rw [h1]; ring, by rw [h2]; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h1]; ring, by rw [h2]; ring⟩
  have hLu : L.det = 1 ∨ L.det = -1 := Int.isUnit_iff.1 hL
  set ε : ℝ := ε₀ * ((σ * L.det : ℤ) : ℝ) with hε
  -- `L k₀ = σ det L (N, M)`
  have hvec : ∀ c : ℝ,
      ((L 0 0 : ℝ) * (c • ((N₀ : ℝ), (M₀ : ℝ))).1 + L 0 1 * (c • ((N₀ : ℝ), (M₀ : ℝ))).2,
        (L 1 0 : ℝ) * (c • ((N₀ : ℝ), (M₀ : ℝ))).1 + L 1 1 * (c • ((N₀ : ℝ), (M₀ : ℝ))).2) =
      (c * ((σ * L.det : ℤ) : ℝ)) • ((N : ℝ), (M : ℝ)) := by
    intro c
    rw [hM₀, hN₀, hdet]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> push_cast <;> ring
  have hXfun : X₀ = fun u => X (changeAngles L d u) := funext hXd
  have hXdiff := chart_differentiable hX.1
  -- every point of the leaf is reached by `X₀`
  have hsurj : ∀ u, ∃ u₀, X₀ u₀ = X u := fun u => by
    have : X u ∈ Set.range X₀ := by rw [hX₀.1.range_eq]; exact chart_mem hX.1 u
    exact this
  refine ⟨ε, ?_, fun u => ?_, fun u v => ?_⟩
  · rcases hε₀ with rfl | rfl <;> rcases hσ with rfl | rfl <;> rcases hLu with h | h <;>
      simp [hε, h]
  · obtain ⟨u₀, hu₀⟩ := hsurj u
    rw [← hu₀, hK u₀, hXfun, fderiv_comp_changeAngles hXdiff L d u₀]
    rw [hXd] at hu₀
    rw [fderiv_eq_of_eq hF hX.1 hu₀, hvec ε₀]
  · obtain ⟨u₀, hu₀⟩ := hsurj u
    rw [← hu₀, hΦ u₀ v, hXd, changeAngles_add]
    rw [hXd] at hu₀
    have e : ((L 0 0 : ℝ) * (v • ε₀ • ((N₀ : ℝ), (M₀ : ℝ))).1 +
        L 0 1 * (v • ε₀ • ((N₀ : ℝ), (M₀ : ℝ))).2,
        (L 1 0 : ℝ) * (v • ε₀ • ((N₀ : ℝ), (M₀ : ℝ))).1 +
        L 1 1 * (v • ε₀ • ((N₀ : ℝ), (M₀ : ℝ))).2) = v • ε • ((N : ℝ), (M : ℝ)) := by
      rw [smul_smul, hvec (v * ε₀), smul_smul, hε, mul_assoc]
    rw [e]
    exact chart_eq_add hX.1 hu₀ _

/-- The field strength is invariant along the action vector `(N, M)` of a primitive phase
(`F(Φ_v x) = F(x)` in `RegularAngularAction`). -/
theorem strength_add_actionVector {X : ℝ × ℝ → E3} {M N : ℤ} {b : ℝ → ℝ}
    (h : HasPrimitivePhase B X M N b) (u : ℝ × ℝ) (c : ℝ) :
    ‖B (X (u + c • ((N : ℝ), (M : ℝ))))‖ = ‖B (X u)‖ := by
  rw [h.2.2.2, h.2.2.2]
  congr 1
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- One sign along a family: if a continuous field `K` is `± DX_t(u) k` on every leaf of a joint
family on a connected open set, the sign does not depend on the leaf (the orientation clause of
`RegularAngularAction`). -/
theorem sign_const_of_family {D : Set ℝ} (hD : IsOpen D)
    (hDc : IsPreconnected D) {X : ℝ → ℝ × ℝ → E3} (hX : IsJointFamily V B s D X)
    {K : E3 → E3} (hK : ContinuousOn K V) {k : ℝ × ℝ} (hk : k ≠ 0)
    (hε : ∀ t ∈ D, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ u, K (X t u) = fderiv ℝ (X t) u (ε • k))
    {t₀ : ℝ} (ht₀ : t₀ ∈ D) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ∈ D, ∀ u, K (X t u) = fderiv ℝ (X t) u (ε • k) := by
  set g : ℝ → E3 := fun t => fderiv ℝ (X t) 0 k
  have hg : ContinuousOn g D := continuousOn_fderiv_slice hD hX 0 k
  have hg0 : ∀ t ∈ D, g t ≠ 0 := fun t ht h0 =>
    hk ((hX.chart t ht).immersion 0 (by rw [map_zero]; exact h0))
  have hm : Set.MapsTo (fun t => X t 0) D V := fun t ht => (chart_mem (hX.chart t ht) 0).1
  have hKc : ContinuousOn (fun t => K (X t 0)) D := hK.comp (continuousOn_base hX 0) hm
  set f : ℝ → ℝ := fun t => inner ℝ (K (X t 0)) (g t) / ‖g t‖ ^ 2
  have hf : ContinuousOn f D :=
    (ContinuousOn.inner (𝕜 := ℝ) hKc hg).div (hg.norm.pow 2)
      fun t ht => pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 t ht))
  have hfε : ∀ t ∈ D, ∀ ε : ℝ, (∀ u, K (X t u) = fderiv ℝ (X t) u (ε • k)) → f t = ε := by
    intro t ht ε hu
    have : ‖g t‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hg0 t ht))
    simp only [f, hu 0, map_smul, inner_smul_left]
    simp only [g] at this ⊢
    field_simp
    simp only [conj_trivial, real_inner_self_eq_norm_sq]
    exact mul_div_cancel_right₀ ε this
  obtain ⟨ε₀, hε₀, hu₀⟩ := hε t₀ ht₀
  refine ⟨ε₀, hε₀, fun t ht => ?_⟩
  obtain ⟨ε, hε', hu⟩ := hε t ht
  have hint : ∀ r ∈ D, ∃ m : ℤ, f r = m := by
    intro r hr
    obtain ⟨ε', hε'', hu'⟩ := hε r hr
    rw [hfε r hr ε' hu']
    rcases hε'' with rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  have := eq_of_int_valued hD hDc hf hint ht₀ ht
  rw [hfε t ht ε hu, hfε t₀ ht₀ ε₀ hu₀] at this
  rw [← this]
  exact hu

/-! ### Smooth orbit maps of a joint family -/

/-- A joint family is a level map on `D × ℝ²`. -/
theorem levelMap_of_family (hF : FrameHyp V B s) {D : Set ℝ} (hD : IsOpen D)
    {X : ℝ → ℝ × ℝ → E3} (hX : IsJointFamily V B s D X) :
    LevelMap s (Function.uncurry X) (D ×ˢ Set.univ) where
  isOpen := hD.prod isOpen_univ
  smooth q hq := family_contDiffAt hD hX hq.1 q.2
  label q hq :=
    (hF.contDiffAt_label (chart_mem (hX.chart q.1 hq.1) q.2).1).differentiableAt (by simp)
  level q hq := (chart_mem (hX.chart q.1 hq.1) q.2).2
  slice q hq := (hX.chart q.1 hq.1).immersion q.2

/-- A smooth local inverse of a level map. -/
theorem LevelMap.exists_local_inverse {F : ℝ × (ℝ × ℝ) → E3} {Ω : Set (ℝ × (ℝ × ℝ))}
    (h : LevelMap s F Ω) {q : ℝ × (ℝ × ℝ)} (hq : q ∈ Ω) :
    ∃ U ∈ 𝓝 (F q), ∃ g : E3 → ℝ × (ℝ × ℝ), g (F q) = q ∧
      ∀ y ∈ U, F (g y) = y ∧ g y ∈ Ω ∧ ContDiffAt ℝ ∞ g y := by
  have hFc := h.smooth q hq
  set Φ := hFc.toOpenPartialHomeomorph F (h.hasFDerivAt hq) (by simp)
  have hsrc : q ∈ Φ.source := hFc.mem_toOpenPartialHomeomorph_source _ _
  have htgt : F q ∈ Φ.target :=
    hFc.image_mem_toOpenPartialHomeomorph_target (h.hasFDerivAt hq) (by simp)
  have hg0 : Φ.symm (F q) = q := Φ.left_inv hsrc
  have hev1 : ∀ᶠ y in 𝓝 (F q), y ∈ Φ.target := Φ.open_target.mem_nhds htgt
  have hev2 : ∀ᶠ y in 𝓝 (F q), Φ.symm y ∈ Ω :=
    (Φ.continuousAt_symm htgt).preimage_mem_nhds (by rw [hg0]; exact h.isOpen.mem_nhds hq)
  have hev : ∀ᶠ y in 𝓝 (F q), y ∈ Φ.target ∧ Φ.symm y ∈ Ω := hev1.and hev2
  exact ⟨_, hev, Φ.symm, hg0, fun y hy => ⟨Φ.right_inv hy.1, hy.2,
    Φ.contDiffAt_symm hy.1 (h.hasFDerivAt hy.2) (h.smooth _ hy.2)⟩⟩

/-- Orbits that are straight lines `u ↦ u + v k` in the charts of a joint family form a smooth
map on `ℝ × s⁻¹(D)` (toward the smoothness of the circle action in `RegularAngularAction`). -/
theorem contDiffOn_orbit (hF : FrameHyp V B s) {D : Set ℝ} (hD : IsOpen D)
    {X : ℝ → ℝ × ℝ → E3} (hX : IsJointFamily V B s D X) (k : ℝ × ℝ) {Φ : ℝ → E3 → E3}
    (hΦ : ∀ t ∈ D, ∀ u : ℝ × ℝ, ∀ v : ℝ, Φ v (X t u) = X t (u + v • k)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E3 => Φ p.1 p.2) (Set.univ ×ˢ {x | x ∈ V ∧ s x ∈ D}) := by
  intro p hp
  obtain ⟨-, hpV, hpD⟩ := hp
  have hmem : p.2 ∈ Set.range (X (s p.2)) := by
    rw [(hX.chart _ hpD).range_eq]; exact ⟨hpV, rfl⟩
  obtain ⟨u₀, hu₀⟩ := hmem
  obtain ⟨U, hU, g, -, hg⟩ :=
    (levelMap_of_family hF hD hX).exists_local_inverse (q := (s p.2, u₀)) ⟨hpD, trivial⟩
  have hFq : Function.uncurry X (s p.2, u₀) = p.2 := hu₀
  rw [hFq] at hU
  apply ContDiffAt.contDiffWithinAt
  have heq : (fun p' : ℝ × E3 => Function.uncurry X ((g p'.2).1, (g p'.2).2 + p'.1 • k)) =ᶠ[𝓝 p]
      fun p' => Φ p'.1 p'.2 := by
    have : ∀ᶠ p' : ℝ × E3 in 𝓝 p, p'.2 ∈ U := continuousAt_snd.preimage_mem_nhds hU
    filter_upwards [this] with p' hp'
    obtain ⟨h1, h2, -⟩ := hg p'.2 hp'
    conv_rhs => rw [← h1]
    exact (hΦ _ h2.1 _ _).symm
  refine ContDiffAt.congr_of_eventuallyEq ?_ heq.symm
  obtain ⟨-, h2, h3⟩ := hg p.2 (mem_of_mem_nhds hU)
  have hin : ContDiffAt ℝ ∞
      (fun p' : ℝ × E3 => (((g p'.2).1, (g p'.2).2 + p'.1 • k) : ℝ × (ℝ × ℝ))) p :=
    ((h3.comp p contDiffAt_snd).fst).prodMk
      (((h3.comp p contDiffAt_snd).snd).add (contDiffAt_fst.smul contDiffAt_const))
  exact ContDiffAt.comp p (family_contDiffAt hD hX h2.1 _) hin

end QS.JointBoozer
