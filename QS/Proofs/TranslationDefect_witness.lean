module

public import QS.Statements.TranslationDefect_witness
import QS.Proofs.FamilyTranslation_witness
import QS.Proofs.RegularActionCalc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Choose

namespace QS

open FillingExample JointBoozer RegularAction
open scoped ContDiff

/-- Translate θ on the resonant band. Smoothness comes from the orbit formula,
even though the chosen lifts need not be continuous. -/
private theorem meridianTranslation {p₀ : ℝ} {X : ℝ → ℝ × ℝ → E3}
    (band : IsRegularBand (U \ Γ) resonant (fun _ => p₀) s I)
    (fam : IsJointFamily (U \ Γ) resonant s I X) :
    ∃ (Φ : ℝ → E3 → E3) (Z : E3 → E3), IsFamilyTranslation (U \ Γ) resonant s I X 0 1 Φ Z := by
  let V := U \ Γ
  let k : ℝ × ℝ := (1, 0)
  have ht : ∀ x ∈ V, s x ∈ I := fun x hx => band.label.image_eq ▸ Set.mem_image_of_mem s hx
  have lifts : ∀ x ∈ V, ∃ u, X (s x) u = x := by
    intro x hx
    change x ∈ Set.range (X (s x))
    rw [(fam.chart _ (ht x hx)).range_eq]
    exact ⟨hx, rfl⟩
  choose! a ha using lifts
  let Φ := fun (v : ℝ) (x : E3) => X (s x) (a x + v • k)
  have orb : ∀ t ∈ I, ∀ u v, Φ v (X t u) = X t (u + v • k) := by
    intro t ht' u v
    have hu := chart_mem (fam.chart _ ht') u
    have eq := ha _ hu.1
    unfold Φ
    rw [hu.2] at eq ⊢
    exact chart_eq_add (fam.chart _ ht') eq _
  have smooth : ContDiffOn ℝ ∞ (Function.uncurry Φ) (Set.univ ×ˢ V) :=
    (contDiffOn_orbit (frameHyp_of_band band) band.label.interval_open fam k orb).mono
      (fun p hp => ⟨hp.1, hp.2, ht p.2 hp.2⟩)
  let Z := fun x => fderiv ℝ (Function.uncurry Φ) (0, x) (1, 0)
  have hs : ∀ x ∈ V, ContDiffAt ℝ ∞ (Function.uncurry Φ) (0, x) :=
    fun x hx => smooth.contDiffAt
      ((isOpen_univ.prod band.label.isOpen).mem_nhds ⟨trivial, hx⟩)
  have vel (t) (h : t ∈ I) (u : ℝ × ℝ) (v : ℝ) :
      HasDerivAt (fun w => Φ w (X t u)) (fderiv ℝ (X t) (u + v • k) k) v := by
    have line : HasDerivAt (fun w : ℝ => u + w • k) k v := by
      simpa using ((hasDerivAt_id v).smul_const k).const_add u
    rw [show (fun w => Φ w (X t u)) = (X t ∘ fun w : ℝ => u + w • k) from
      funext (orb t h u)]
    exact ((chart_differentiable (fam.chart t h)) _).hasFDerivAt.comp_hasDerivAt v line
  have gen (t) (h : t ∈ I) (u : ℝ × ℝ) : Z (X t u) = fderiv ℝ (X t) u k := by
    have h0 := hasDerivAt_slice_fst (F := Φ)
      ((hs _ (chart_mem (fam.chart t h) u).1).differentiableAt (by simp))
    simpa only [zero_smul, add_zero] using h0.unique (vel t h u 0)
  have mem (x) (hx : x ∈ V) (v : ℝ) : Φ v x ∈ V :=
    (chart_mem (fam.chart _ (ht x hx)) _).1
  have zero (x) (hx : x ∈ V) : Φ 0 x = x := by simp [Φ, ha x hx]
  have add (x) (hx : x ∈ V) (v w : ℝ) : Φ (v + w) x = Φ v (Φ w x) := by
    change X (s x) (a x + (v + w) • k) = Φ v (X (s x) (a x + w • k))
    rw [orb _ (ht x hx), add_smul, add_comm (v • k), add_assoc]
  refine ⟨Φ, Z, fam, by decide, ⟨smooth, ?_, ?_, ?_, zero, add, ?_, ?_⟩, ?_⟩
  · intro x hx
    have d : ContDiffAt ℝ ∞ (fun x : E3 => ((0 : ℝ), x)) x :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (((hs x hx).fderiv_right (m := ∞) (by simp)).comp x d).clm_apply
      contDiffAt_const |>.contDiffWithinAt
  · intro x hx
    have inj := (fam.chart _ (ht x hx)).immersion (a x)
    have hne : k ≠ 0 := by simp [k]
    have h := gen _ (ht x hx) (a x)
    rw [ha x hx] at h
    rw [h]
    exact fun eq => hne (inj (eq.trans (map_zero _).symm))
  · intro v
    exact Set.Subset.antisymm (Set.image_subset_iff.mpr (fun x hx => mem x hx v))
      (fun y hy => ⟨Φ (-v) y, mem y hy _, by rw [← add y hy, add_neg_cancel, zero y hy]⟩)
  · intro x hx v
    have e : Φ v x = x ↔ X (s x) (a x + v • k) = X (s x) (a x) := by
      rw [ha x hx]
    rw [e, (fam.chart _ (ht x hx)).fibers]
    simp [k, sameAngle_add_iff, show SameAngle (a x).2 (a x).2 from ⟨0, by simp⟩]
  · intro x hx v
    have h := vel _ (ht x hx) (a x) v
    rw [ha x hx] at h
    change HasDerivAt _ (Z (X (s x) (a x + v • k))) v
    rw [gen _ (ht x hx)]
    exact h
  · intro t h
    simpa only [HasAngularOrbit, one_smul, Int.cast_one, Int.cast_zero] using
      (show ∀ u, Z (X t u) = fderiv ℝ (X t) u k ∧ ∀ v, Φ v (X t u) = X t (u + v • k)
        from fun u => ⟨gen t h u, orb t h u⟩)

public theorem TranslationDefect_witness.proof : TranslationDefect_witness := by
  intro p₀
  obtain ⟨band, X, rot, phase⟩ := FamilyTranslation_witness.proof p₀
  obtain ⟨Φ, Z, tr⟩ := meridianTranslation band rot.family
  refine ⟨band, X, Φ, Z, tr, ?_⟩
  intro t ht
  obtain ⟨b, _, _, ⟨u, w, ne⟩, norm⟩ := phase t ht
  let c := fun v => Φ v (X t 0)
  have orb (v : ℝ) : c v = X t (v, 0) := by
    simpa [c] using (tr.orbit t ht 0).2 v
  have mem (v) : c v ∈ leaf (U \ Γ) s t := by
    rw [orb]
    exact chart_mem (tr.family.chart t ht) _
  have pos (v) : 0 < strengthSq resonant (c v) :=
    pow_pos (norm_pos_iff.mpr (band.equilibrium.nonzero _ (mem v).1)) _
  let f := fun v => Real.log (strengthSq resonant (c v))
  have df (v) : HasDerivAt f (translationSigma resonant Z (c v)) v := by
    have dF : DifferentiableAt ℝ (strengthSq resonant) (c v) :=
      (((frameHyp_of_band band).contDiffAt_field (mem v).1).norm_sq ℝ).differentiableAt
        (by simp)
    have dlog := (Real.differentiableAt_log (pos v).ne').comp (c v) dF
    exact dlog.hasFDerivAt.comp_hasDerivAt v
      (tr.action.velocity _ (chart_mem (tr.family.chart t ht) 0).1 v)
  by_contra! h
  have eq := is_const_of_deriv_eq_zero (fun v => (df v).differentiableAt)
    (fun v => (df v).deriv.trans (h _ (mem v))) u w
  have hsq := Real.log_injOn_pos (Set.mem_Ioi.mpr (pos u)) (Set.mem_Ioi.mpr (pos w)) eq
  have hn := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  rw [orb, orb, norm, norm] at hn
  exact ne (by simpa using hn)

end QS
