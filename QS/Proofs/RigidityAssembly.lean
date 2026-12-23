module

public import QS.Statements.Rigidity
public import QS.Statements.AngularRigidity
public import QS.Statements.FillingBand
public import QS.Statements.InnerVariation
public import QS.Statements.InnerFilling
public import QS.Statements.IsodynamicContinuation
public import QS.Statements.QuasisymmetricMarking
import QS.Proofs.ProfileForceFreeAssembly

/-! # How the six conclusions of `QS.Rigidity` fit together

Write `V = U \ Γ` and `J = s '' V`.

1. `FillingBand`: the equilibrium on `U`, the regular band on `V` and joint charts.
2. `InnerVariation`: an attained `t₀` with varying strength on every `S_t`, `t ≤ t₀`.
   This is conclusion 3.
3. `InnerFilling`: the strict sublevel `W = Γ ∪ {x ∈ V | s x < t₀}` is an angular filling
   on `D = J ∩ (-∞, t₀)`.
4. `AngularRigidity` on `W` gives the circle `(o, e, r)` (conclusion 1) and a rotation of `W`.
5. `Rigidity_start` shows that this rotation preserves the band `{x ∈ V | s x ∈ D} = W \ Γ` and
   its leaves.
6. `IsodynamicContinuation` continues it to `V` and every leaf of `J`.
7. Since `U = W ∪ V`, `Rigidity_union` combines the rotations of `W` and `V` to give conclusion
   2.
8. `QuasisymmetricMarking` for this circle and rotation gives conclusions 4 and 5.
9. `ProfileForceFree.of_charts` gives conclusion 6.

`Rigidity_of` takes the six results in steps 1–4, 6 and 8 as hypotheses and applies
`ProfileForceFree.of_charts` directly. -/

namespace QS

open Set

/-- Step 5. The band of the inner solid is its punctured part. -/
theorem Rigidity_band_eq {U Γ : Set E3} {s : E3 → ℝ} {t₀ : ℝ} :
    {x ∈ U \ Γ | s x ∈ s '' (U \ Γ) ∩ Iio t₀} = (Γ ∪ {x ∈ U \ Γ | s x < t₀}) \ Γ := by
  ext x
  constructor
  · rintro ⟨hx, _, hlt⟩
    exact ⟨Or.inr ⟨hx, hlt⟩, hx.2⟩
  · rintro ⟨hx | ⟨hx, hlt⟩, hn⟩
    · exact (hn hx).elim
    exact ⟨hx, mem_image_of_mem s hx, hlt⟩

/-- Step 5. A rotation of an angular filling that preserves each leaf of its label interval
preserves its punctured part, as a band with empty core. -/
theorem Rigidity_start {W Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {D : Set ℝ} {o e : E3}
    (hw : IsAngularFilling W Γ B p s D) (hR : IsRotationSymmetry W Γ B s D o e) :
    IsRotationSymmetry (W \ Γ) ∅ B s D o e := by
  intro v
  rw [sdiff_empty]
  obtain ⟨_, field, levels⟩ := hR v
  have mem : ∀ x ∈ W \ Γ, s x ∈ D := fun x hx =>
    hw.label.image_eq ▸ mem_image_of_mem s hx
  refine ⟨Subset.antisymm ?_ ?_, fun x hx => field x hx.1, levels⟩
  · rintro _ ⟨x, hx, rfl⟩
    have htx : rotatePoint o e v x ∈ leaf (W \ Γ) s (s x) := by
      rw [← levels _ (mem x hx)]
      exact ⟨x, ⟨hx, rfl⟩, rfl⟩
    exact htx.1
  · intro x hx
    have hx' : x ∈ leaf (W \ Γ) s (s x) := ⟨hx, rfl⟩
    rw [← levels _ (mem x hx)] at hx'
    obtain ⟨y, hy, heq⟩ := hx'
    exact ⟨y, hy.1, heq⟩

/-- Step 7. A domain containing the core is the union of a set containing the core and
the punctured domain. -/
theorem Rigidity_cover {U Γ : Set E3} {s : E3 → ℝ} {t₀ : ℝ} (hΓ : Γ ⊆ U) :
    (Γ ∪ {x ∈ U \ Γ | s x < t₀}) ∪ (U \ Γ) = U := by
  ext x
  constructor
  · rintro ((hx | hx) | hx)
    · exact hΓ hx
    · exact hx.1.1
    · exact hx.1
  · intro hx
    by_cases hx' : x ∈ Γ
    · exact Or.inl (Or.inl hx')
    · exact Or.inr ⟨hx, hx'⟩

/-- Step 7. The rotation of the inner solid and the rotation of the band join to a rotation of
`U = W ∪ V`. The leaves are those of the band. -/
theorem Rigidity_union {U Γ W : Set E3} {B : E3 → E3} {s : E3 → ℝ} {D J : Set ℝ} {o e : E3}
    (hcover : W ∪ (U \ Γ) = U) (hW : IsRotationSymmetry W Γ B s D o e)
    (hV : IsRotationSymmetry (U \ Γ) ∅ B s J o e) : IsRotationSymmetry U Γ B s J o e := by
  intro v
  obtain ⟨dom, field, levels⟩ := hV v
  rw [sdiff_empty] at levels
  refine ⟨?_, ?_, levels⟩
  · rw [← hcover, image_union, (hW v).1, dom]
  · intro x hx
    rw [← hcover] at hx
    exact hx.elim ((hW v).2.1 x) (field x)

/-- Derive `QS.Rigidity` from the six results above. The circle and rotation given by
`AngularRigidity` on the inner solid fix the geometry for continuation, marking and the
force-free profile. -/
public theorem Rigidity_of (h41 : AngularRigidity) (b1 : FillingBand) (b2 : InnerVariation)
    (b3 : InnerFilling) (b4 : IsodynamicContinuation) (b5 : QuasisymmetricMarking) :
    Rigidity := by
  intro U Γ B p s h
  obtain ⟨eqm, -, -, -, reg, charts⟩ := b1 U Γ B p s h
  obtain ⟨t₀, ht₀, varies⟩ := b2 U Γ B p s eqm h.axis h.label reg.label.pressure
  have hw : IsAngularFilling (Γ ∪ {x ∈ U \ Γ | s x < t₀}) Γ B p s (s '' (U \ Γ) ∩ Iio t₀) :=
    b3 U Γ B p s h t₀ ht₀ (fun t ht hlt => varies t ht hlt.le)
  obtain ⟨o, e, r, circle, inner⟩ := h41 _ Γ B p s _ hw
  have hD : IsBandInterval (s '' (U \ Γ)) (s '' (U \ Γ) ∩ Iio t₀) :=
    ⟨inter_subset_left, hw.label.interval_open, hw.label.interval_connected,
      hw.label.interval_nonempty⟩
  have start : IsRotationSymmetry {x ∈ U \ Γ | s x ∈ s '' (U \ Γ) ∩ Iio t₀} ∅ B s
      (s '' (U \ Γ) ∩ Iio t₀) o e := by
    rw [Rigidity_band_eq]
    exact Rigidity_start hw inner
  have full := b4 (U \ Γ) B p s (s '' (U \ Γ)) reg h.quasisymmetric o e circle.1 _ hD start
  have symm : IsRotationSymmetry U Γ B s (s '' (U \ Γ)) o e :=
    Rigidity_union (Rigidity_cover h.axis.1) inner full
  obtain ⟨hel, phase⟩ := b5 U Γ B p s h o e r circle symm
  exact ⟨o, e, r, circle, symm, ⟨t₀, ht₀, varies⟩, hel, phase,
    ProfileForceFree.of_charts eqm reg.label charts circle.1 symm⟩

end QS
