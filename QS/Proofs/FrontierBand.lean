module

public import QS.Defs.FamilyTranslation
import QS.Proofs.ProfileForceFreeRotation
import Mathlib.Topology.Order.LeftRightNhds

/-! Band bookkeeping for the continuation and varying frontier arguments
(`statements/IsodynamicContinuation_of.md`, `statements/VaryingFrontier.md`).

* The part `{x ∈ V | s x ∈ E}` of a regular band over a band interval `E` is a regular band
  over `E` with the same leaves (`regularBand_sep`); quasisymmetry and joint families restrict.
* A rotation symmetry of `{x ∈ V | s x ∈ E}` over `E` is the same as a rotation symmetry of each
  leaf over `E` (`isRotationSymmetry_sep_iff`). This makes unions of symmetric intervals trivial. -/

public section

namespace QS
namespace FrontierBand

open Set Filter Topology

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I E D : Set ℝ}

/-- Over a label of `E`, the leaf of the part over `E` is the full leaf. -/
theorem leaf_sep {t : ℝ} (ht : t ∈ E) : leaf {x ∈ V | s x ∈ E} s t = leaf V s t := by
  ext x
  simp only [leaf, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx, -⟩, h⟩
    exact ⟨hx, h⟩
  · rintro ⟨hx, rfl⟩
    exact ⟨⟨hx, ht⟩, rfl⟩

theorem isBandInterval_self (hE : IsBandInterval I E) : IsBandInterval E E :=
  ⟨subset_rfl, hE.2⟩

theorem isBandInterval_trans (hE : IsBandInterval I E) (hD : IsBandInterval E D) :
    IsBandInterval I D :=
  ⟨hD.1.trans hE.1, hD.2⟩

/-- Cutting a band interval by an open order-connected set, when they meet. -/
theorem isBandInterval_inter (hE : IsBandInterval I E) {H : Set ℝ} (hH : IsOpen H)
    (hHc : H.OrdConnected) (hne : (E ∩ H).Nonempty) : IsBandInterval E (E ∩ H) :=
  ⟨inter_subset_left, hE.2.1.inter hH, hE.2.2.1.inter hHc, hne⟩

/-- An open set about `t` meets every interval `(a, t)`. -/
theorem nonempty_inter_Ioo_left {E : Set ℝ} {a t : ℝ} (hE : IsOpen E) (ht : t ∈ E) (h : a < t) :
    (E ∩ Ioo a t).Nonempty :=
  Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (hE.mem_nhds ht))
    (Ioo_mem_nhdsLT h))

/-- An open set about `t` meets every interval `(t, b)`. -/
theorem nonempty_inter_Ioo_right {E : Set ℝ} {t b : ℝ} (hE : IsOpen E) (ht : t ∈ E) (h : t < b) :
    (E ∩ Ioo t b).Nonempty :=
  Filter.nonempty_of_mem (Filter.inter_mem (nhdsWithin_le_nhds (hE.mem_nhds ht))
    (Ioo_mem_nhdsGT h))

theorem isEquilibrium_mono {U W : Set E3} (h : IsEquilibrium U B p) (hW : IsOpen W)
    (hsub : W ⊆ U) : IsEquilibrium W B p :=
  ⟨hW, h.field_smooth.mono hsub, h.pressure_smooth.mono hsub, fun x hx => h.nonzero x (hsub hx),
    fun x hx => h.solenoidal x (hsub hx), fun x hx => h.balance x (hsub hx)⟩

theorem isOpen_sep (band : IsRegularBand V B p s I) (hE : IsOpen E) :
    IsOpen {x ∈ V | s x ∈ E} :=
  band.label.smooth.continuousOn.isOpen_inter_preimage band.label.isOpen hE

/-- The restriction lemma: the part of a regular band over a band interval. -/
theorem regularBand_sep (band : IsRegularBand V B p s I) (hE : IsBandInterval I E) :
    IsRegularBand {x ∈ V | s x ∈ E} B p s E where
  equilibrium := isEquilibrium_mono band.equilibrium (isOpen_sep band hE.2.1) fun _ hx => hx.1
  label :=
    { isOpen := isOpen_sep band hE.2.1
      interval_open := hE.2.1
      interval_connected := hE.2.2.1
      interval_nonempty := hE.2.2.2
      image_eq := by
        ext t
        constructor
        · rintro ⟨x, ⟨-, hx⟩, rfl⟩
          exact hx
        · intro ht
          have h : t ∈ s '' V := by rw [band.label.image_eq]; exact hE.1 ht
          obtain ⟨x, hx, rfl⟩ := h
          exact ⟨x, ⟨hx, ht⟩, rfl⟩
      smooth := band.label.smooth.mono fun _ hx => hx.1
      regular := fun x hx => band.label.regular x hx.1
      tangent := fun x hx => band.label.tangent x hx.1
      compact := fun t ht => by rw [leaf_sep ht]; exact band.label.compact t (hE.1 ht)
      connected := fun t ht => by rw [leaf_sep ht]; exact band.label.connected t (hE.1 ht)
      pressure := fun t ht => by rw [leaf_sep ht]; exact band.label.pressure t (hE.1 ht) }

theorem quasisymmetric_sep (qs : ∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s)
    (hE : IsBandInterval I E) : ∀ t ∈ E, IsQuasisymmetricOn (leaf {x ∈ V | s x ∈ E} s t) B s :=
  fun t ht => by rw [leaf_sep ht]; exact qs t (hE.1 ht)

/-- A joint family restricts to a smaller interval and to the part of the band over `E`. -/
theorem jointFamily_sep {X : ℝ → ℝ × ℝ → E3} (fam : IsJointFamily V B s D X) {W : Set ℝ}
    (hWD : W ⊆ D) (hWE : W ⊆ E) : IsJointFamily {x ∈ V | s x ∈ E} B s W X where
  smooth := fam.smooth.mono (prod_mono hWD subset_rfl)
  chart t ht := by rw [leaf_sep (hWE ht)]; exact fam.chart t (hWD ht)

theorem jointFamily_mono {X : ℝ → ℝ × ℝ → E3} (fam : IsJointFamily V B s D X) {W : Set ℝ}
    (hWD : W ⊆ D) : IsJointFamily V B s W X where
  smooth := fam.smooth.mono (prod_mono hWD subset_rfl)
  chart t ht := fam.chart t (hWD ht)

/-- The points of a family lie on their leaf. -/
theorem mem_leaf {X : ℝ → ℝ × ℝ → E3} (fam : IsJointFamily V B s D X) {t : ℝ} (ht : t ∈ D)
    (u : ℝ × ℝ) : X t u ∈ leaf V s t := by
  rw [← (fam.chart t ht).range_eq]
  exact mem_range_self u

/-- The field strength along a fixed lifted angle is continuous in the label. -/
theorem continuousOn_norm_field (band : IsRegularBand V B p s I) {X : ℝ → ℝ × ℝ → E3}
    (fam : IsJointFamily V B s D X) (u : ℝ × ℝ) : ContinuousOn (fun t => ‖B (X t u)‖) D := by
  have hX : ContinuousOn (fun t => X t u) D :=
    fam.smooth.continuousOn.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, mem_univ u⟩
  exact (band.equilibrium.field_smooth.continuousOn.comp hX
    fun t ht => (mem_leaf fam ht u).1).norm

/-- The rotation about a unit axis preserves lengths. -/
theorem norm_rotateVector {e : E3} (he : ‖e‖ = 1) (v : ℝ) (y : E3) :
    ‖rotateVector e v y‖ = ‖y‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ProfileForceFree.norm_sq_rotateVector he v y)

/-- Rotation symmetry of one leaf: every angle maps the leaf onto itself and the field to its
rotation there. -/
@[expose] def LeafSymmetric (V : Set E3) (B : E3 → E3) (s : E3 → ℝ) (o e : E3) (t : ℝ) : Prop :=
  ∀ v : ℝ, rotatePoint o e v '' leaf V s t = leaf V s t ∧
    ∀ x ∈ leaf V s t, B (rotatePoint o e v x) = rotateVector e v (B x)

theorem leafSymmetric_sep {o e : E3} {t : ℝ} (ht : t ∈ E) :
    LeafSymmetric {x ∈ V | s x ∈ E} B s o e t ↔ LeafSymmetric V B s o e t := by
  unfold LeafSymmetric
  rw [leaf_sep ht]

/-- A rotation symmetry over `E` is a rotation symmetry of every leaf over `E`. -/
theorem isRotationSymmetry_sep_iff {o e : E3} :
    IsRotationSymmetry {x ∈ V | s x ∈ E} ∅ B s E o e ↔ ∀ t ∈ E, LeafSymmetric V B s o e t := by
  constructor
  · intro h t ht v
    have h3 := (h v).2.2 t ht
    rw [sdiff_empty, leaf_sep ht] at h3
    refine ⟨h3, fun x hx => (h v).2.1 x ⟨hx.1, ?_⟩⟩
    rw [hx.2]
    exact ht
  · intro h v
    refine ⟨?_, fun x hx => (h (s x) hx.2 v).2 x ⟨hx.1, rfl⟩, fun t ht => ?_⟩
    · ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        have hy : rotatePoint o e v x ∈ leaf V s (s x) := by
          rw [← (h (s x) hx.2 v).1]
          exact mem_image_of_mem _ ⟨hx.1, rfl⟩
        refine ⟨hy.1, ?_⟩
        rw [hy.2]
        exact hx.2
      · intro hy
        have hy' : y ∈ rotatePoint o e v '' leaf V s (s y) := by
          rw [(h (s y) hy.2 v).1]
          exact ⟨hy.1, rfl⟩
        obtain ⟨x, hx, hxy⟩ := hy'
        refine ⟨x, ⟨hx.1, ?_⟩, hxy⟩
        rw [hx.2]
        exact hy.2
    · rw [sdiff_empty, leaf_sep ht]
      exact (h t ht v).1

/-- Symmetry of every leaf of a band gives the symmetry of the band. -/
theorem isRotationSymmetry_of_leaves {o e : E3} (himage : s '' V = I)
    (h : ∀ t ∈ I, LeafSymmetric V B s o e t) : IsRotationSymmetry V ∅ B s I o e := by
  have hV : {x ∈ V | s x ∈ I} = V :=
    sep_eq_self_iff_mem_true.mpr fun x hx => himage ▸ mem_image_of_mem s hx
  have h' := (isRotationSymmetry_sep_iff (V := V) (B := B) (s := s) (E := I) (o := o)
    (e := e)).mpr h
  rwa [hV] at h'

end FrontierBand
end QS
