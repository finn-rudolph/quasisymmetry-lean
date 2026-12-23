module

public import QS.Defs.FamilyTranslation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import QS.Proofs.RegularActionReverse
import QS.Lib.FrenetCross

/-! Two normalizations for `FlatFrontier`.

(i) Label reversal. Replacing `s, I, X, t₀` by `-s`, `-I`, `t ↦ X (-t)` and `-t₀` keeps the
frontier setting, the flux jets of every order and the conclusion, and exchanges the two sides.
So the known side may be taken below `t₀`.

(ii) Sign of the generator. Replacing `(M, N, Φ_v, Z, e)` by `(-M, -N, Φ_{-v}, -Z, -e)` keeps
the setting, the known side and the conclusion, and changes the sign of `B × Z`. -/

public section

namespace QS.FlatReverse

open Set
open scoped ContDiff

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}

theorem gradient_neg_label (x : E3) : gradient (fun y => -s y) x = -gradient s x := by
  simp only [gradient, fderiv_fun_neg, map_neg]

theorem leaf_neg (t : ℝ) : leaf V (fun y => -s y) t = leaf V s (-t) := by
  ext x
  simp only [leaf, mem_ofPred_eq]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, by linarith⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, by linarith⟩

theorem boozer_neg {X : ℝ × ℝ → E3} {v : ℝ × ℝ} {b c : ℝ}
    (h : HasBoozerCoefficients B s X v b c) :
    HasBoozerCoefficients B (fun y => -s y) X v b (-c) := by
  intro u
  obtain ⟨h1, h2⟩ := h u
  refine ⟨h1, ?_⟩
  simp only [gradient_neg_label, inner_neg_left, norm_neg, neg_div]
  rw [h2]

theorem jointChart_neg {S : Set E3} {X : ℝ × ℝ → E3} (h : IsJointChart S B s X) :
    IsJointChart S B (fun y => -s y) X := by
  obtain ⟨bθ, bφ, cθ, cφ, h1, h2⟩ := h.coefficients
  exact ⟨h.contDiff, h.range_eq, h.fibers, h.immersion,
    ⟨bθ, bφ, -cθ, -cφ, boozer_neg h1, boozer_neg h2⟩⟩

theorem ordConnected_neg {D : Set ℝ} (h : OrdConnected D) : OrdConnected (Neg.neg ⁻¹' D) :=
  ⟨fun _ ha _ hb _ hx => h.out hb ha ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩⟩

theorem isOpen_neg {D : Set ℝ} (h : IsOpen D) : IsOpen (Neg.neg ⁻¹' D) :=
  continuous_neg.isOpen_preimage _ h

theorem nonempty_neg {D : Set ℝ} (h : D.Nonempty) : (Neg.neg ⁻¹' D).Nonempty := by
  obtain ⟨t, ht⟩ := h
  exact ⟨-t, by simpa using ht⟩

theorem regularLabel_neg (h : IsRegularLabel V B p s I) :
    IsRegularLabel V B p (fun y => -s y) (Neg.neg ⁻¹' I) where
  isOpen := h.isOpen
  interval_open := isOpen_neg h.interval_open
  interval_connected := ordConnected_neg h.interval_connected
  interval_nonempty := nonempty_neg h.interval_nonempty
  image_eq := by
    ext t
    simp only [mem_image, mem_preimage]
    rw [← h.image_eq]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by simp⟩
    · rintro ⟨x, hx, hxt⟩; exact ⟨x, hx, by linarith⟩
  smooth := h.smooth.neg
  regular := fun x hx => by
    rw [gradient_neg_label, neg_ne_zero]; exact h.regular x hx
  tangent := fun x hx => by
    rw [gradient_neg_label, inner_neg_right, h.tangent x hx, neg_zero]
  compact := fun t ht => by rw [leaf_neg]; exact h.compact _ ht
  connected := fun t ht => by rw [leaf_neg]; exact h.connected _ ht
  pressure := fun t ht x hx y hy => by
    rw [leaf_neg] at hx hy; exact h.pressure _ ht x hx y hy

theorem regularBand_neg (h : IsRegularBand V B p s I) :
    IsRegularBand V B p (fun y => -s y) (Neg.neg ⁻¹' I) :=
  ⟨h.equilibrium, regularLabel_neg h.label⟩

theorem quasisymmetric_neg (h : ∀ t ∈ I, IsQuasisymmetricOn (leaf V s t) B s) :
    ∀ t ∈ Neg.neg ⁻¹' I, IsQuasisymmetricOn (leaf V (fun y => -s y) t) B (fun y => -s y) := by
  intro t ht
  obtain ⟨X, M, N, b, hX, hc, hb, hper, hB⟩ := h (-t) ht
  rw [leaf_neg]
  exact ⟨X, M, N, b, jointChart_neg hX, hc, hb, hper, hB⟩

theorem jointFamily_neg {X : ℝ → ℝ × ℝ → E3} (h : IsJointFamily V B s I X) :
    IsJointFamily V B (fun y => -s y) (Neg.neg ⁻¹' I) (fun t => X (-t)) where
  smooth := by
    have hm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ) => (-q.1, q.2) := by fun_prop
    exact h.smooth.comp hm.contDiffOn
      (fun q (hq : q ∈ (Neg.neg ⁻¹' I) ×ˢ (univ : Set (ℝ × ℝ))) => ⟨hq.1, mem_univ _⟩)
  chart := fun t ht => by
    rw [leaf_neg]; exact jointChart_neg (h.chart (-t) ht)

theorem matches_neg_iff {D : Set ℝ} {Z : E3 → E3} {o e : E3} :
    MatchesRotationOn V (fun y => -s y) (Neg.neg ⁻¹' D) Z o e ↔ MatchesRotationOn V s D Z o e := by
  constructor
  · intro h t ht
    have := h (-t) (by simpa using ht)
    rwa [leaf_neg, neg_neg] at this
  · intro h t ht
    rw [leaf_neg]; exact h _ ht

theorem preimage_inter_Iio {t₀ : ℝ} :
    Neg.neg ⁻¹' I ∩ Iio (-t₀) = Neg.neg ⁻¹' (I ∩ Ioi t₀) := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

theorem preimage_inter_Ioi {t₀ : ℝ} :
    Neg.neg ⁻¹' I ∩ Ioi (-t₀) = Neg.neg ⁻¹' (I ∩ Iio t₀) := by
  ext t
  simp only [mem_inter_iff, mem_preimage, mem_Iio, mem_Ioi]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩

/-- The reversed frontier setting. -/
theorem frontierSetting_neg {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}
    {o e : E3} {t₀ : ℝ} (h : FrontierSetting V B p s I X M N Φ Z o e t₀) :
    FrontierSetting V B p (fun y => -s y) (Neg.neg ⁻¹' I) (fun t => X (-t)) M N Φ Z o e (-t₀) where
  band := regularBand_neg h.band
  quasisymmetric := quasisymmetric_neg h.quasisymmetric
  translation :=
    ⟨jointFamily_neg h.translation.family, h.translation.coprime, h.translation.action,
      fun t ht => h.translation.orbit (-t) ht⟩
  unit := h.unit
  mem := by simpa using h.mem
  known := by
    rw [preimage_inter_Iio, preimage_inter_Ioi, matches_neg_iff, matches_neg_iff]
    exact h.known.symm

theorem fluxJet_neg {X : ℝ → ℝ × ℝ → E3} {t₀ : ℝ} {n : ℕ} (h : HasFluxStrengthJet B X t₀ n) :
    HasFluxStrengthJet B (fun t => X (-t)) (-t₀) n := by
  intro j hj u u'
  have h1 := iteratedDeriv_comp_neg j (fun t => strengthSq B (X t u)) (-t₀)
  have h2 := iteratedDeriv_comp_neg j (fun t => strengthSq B (X t u')) (-t₀)
  simp only [neg_neg] at h1 h2
  rw [h1, h2, h j hj u u']

theorem continues_of_neg {Z : E3 → E3} {o e : E3} {t₀ : ℝ}
    (h : FrontierSetting.Continues V (fun y => -s y) (Neg.neg ⁻¹' I) Z o e (-t₀)) :
    FrontierSetting.Continues V s I Z o e t₀ := by
  obtain ⟨E, ⟨hEI, hEo, hEc, hEn⟩, hE, hm⟩ := h
  refine ⟨Neg.neg ⁻¹' E, ⟨fun t ht => by simpa using hEI ht, isOpen_neg hEo,
    ordConnected_neg hEc, nonempty_neg hEn⟩, by simpa using hE, ?_⟩
  intro t ht x hx
  exact hm (-t) ht (by rw [leaf_neg, neg_neg]; exact hx)

theorem matches_flip_iff {D : Set ℝ} {Z : E3 → E3} {o e : E3} :
    MatchesRotationOn V s D (-Z) o (-e) ↔ MatchesRotationOn V s D Z o e := by
  have hR : ∀ x, rotationField o (-e) x = -rotationField o e x := fun x => by
    simp only [rotationField, cross_neg_left']
  constructor
  · intro h t ht x hx
    have := h t ht hx
    simp only [Pi.neg_apply, hR, neg_inj] at this
    exact this
  · intro h t ht x hx
    have := h t ht hx
    simp only [Pi.neg_apply, hR, neg_inj]
    exact this

theorem orbit_neg_pair {Φ : ℝ → E3 → E3} {K : E3 → E3} {X : ℝ × ℝ → E3} {M N : ℤ}
    (h : HasAngularOrbit Φ K X M N (-1)) : HasAngularOrbit Φ K X (-M) (-N) 1 := by
  unfold HasAngularOrbit at h ⊢
  have hk : (1 : ℝ) • (((-N : ℤ) : ℝ), ((-M : ℤ) : ℝ)) = (-1 : ℝ) • ((N : ℝ), (M : ℝ)) := by
    simp
  simp only [] at h ⊢
  rw [hk]
  exact h

/-- The setting with the opposite generator. -/
theorem frontierSetting_flip {X : ℝ → ℝ × ℝ → E3} {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3}
    {o e : E3} {t₀ : ℝ} (h : FrontierSetting V B p s I X M N Φ Z o e t₀) :
    FrontierSetting V B p s I X (-M) (-N) (fun v => Φ (-v)) (-Z) o (-e) t₀ where
  band := h.band
  quasisymmetric := h.quasisymmetric
  translation :=
    ⟨h.translation.family, by simpa only [Int.natAbs_neg] using h.translation.coprime,
      RegularAction.IsFreeCircleAction.reverse h.translation.action,
      fun t ht => orbit_neg_pair (RegularAction.hasAngularOrbit_reverse (h.translation.orbit t ht))⟩
  unit := by rw [norm_neg]; exact h.unit
  mem := h.mem
  known := by rw [matches_flip_iff, matches_flip_iff]; exact h.known

end QS.FlatReverse

end
