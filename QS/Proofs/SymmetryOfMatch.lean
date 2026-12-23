module

public import QS.Statements.SymmetryOfMatch
import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.PropagateFlow
import QS.Proofs.ZeroJoinTorus
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! From equality of generators to rotation symmetry (`statements/SymmetryOfMatch.md`).

On `V_E = {x ∈ V | s x ∈ E}` the generator is the rotation field, and `V_E` is invariant, so
every orbit of the translation solves `y' = e × (y - o)` and equals the rotation orbit
(uniqueness for the linear ODE, as in `QS.flow_eq_rotatePoint`). The rotations then preserve
`V_E` and its leaves. On the open set `V_E`, `DΦ_v = Q_v`, so the invariance
`DΦ_v Y = Y ∘ Φ_v` of `Y = B/F` (`FamilyTranslation`) and `|Q_v y| = |y|` give `F ∘ T_v = F`
and then `B ∘ T_v = Q_v B`. -/

namespace QS.Translation

open scoped ContDiff Topology
open Filter

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℤ} {Φ : ℝ → E3 → E3} {Z : E3 → E3} {o e : E3} {E : Set ℝ}

section Match

variable (hb : IsRegularBand V B p s I) (h : IsFamilyTranslation V B s I X M N Φ Z)
  (he : ‖e‖ = 1) (hm : MatchesRotationOn V s E Z o e)
include hb h he hm

omit he hm in
theorem sub_mem {x : E3} (hx : x ∈ {y ∈ V | s y ∈ E}) (v : ℝ) :
    Φ v x ∈ {y ∈ V | s y ∈ E} := by
  obtain ⟨h1, h2⟩ := act_mem hb h hx.1 v
  exact ⟨h1, h2 ▸ hx.2⟩

/-- The translation is the rotation on `V_E`. -/
theorem flow_eq_rot {x : E3} (hx : x ∈ {y ∈ V | s y ∈ E}) (v : ℝ) :
    Φ v x = rotatePoint o e v x := by
  have hZR : ∀ y ∈ {y ∈ V | s y ∈ E}, Z y = rotationField o e y := fun y hy =>
    hm (s y) hy.2 ⟨hy.1, rfl⟩
  have := ODE_solution_unique_univ (v := fun _ => rotationField o e) (s := fun _ => Set.univ)
    (K := ‖crossLeftCLM e‖₊) (t₀ := 0) (f := fun w => Φ w x) (g := fun w => rotatePoint o e w x)
    (fun _ => (lipschitzWith_rotationField o e).lipschitzOnWith)
    (fun t => ⟨by rw [← hZR _ (sub_mem hb h hx t)]; exact h.action.velocity x hx.1 t, trivial⟩)
    (fun t => ⟨hasDerivAt_rotatePoint he x t, trivial⟩)
    (by simp only [h.action.zero x hx.1, rotatePoint_zero])
  exact congrFun this v

/-- A subset of `V_E` invariant under the translation is invariant under the
rotations. -/
theorem image_rot {S : Set E3} (hSW : S ⊆ {y ∈ V | s y ∈ E}) (hS : ∀ y ∈ S, ∀ w, Φ w y ∈ S)
    (v : ℝ) : rotatePoint o e v '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [← flow_eq_rot hb h he hm (hSW hx) v]
    exact hS x hx v
  · intro hy
    refine ⟨Φ (-v) y, hS y hy (-v), ?_⟩
    rw [← flow_eq_rot hb h he hm (hSW (hS y hy (-v))) v, ← h.action.add y (hSW hy).1,
      add_neg_cancel, h.action.zero y (hSW hy).1]

/-- The field rotates. -/
theorem field_rot (hEo : IsOpen E) {x : E3} (hx : x ∈ {y ∈ V | s y ∈ E}) (v : ℝ) :
    B (rotatePoint o e v x) = rotateVector e v (B x) := by
  have hW : IsOpen {y ∈ V | s y ∈ E} :=
    hb.label.smooth.continuousOn.isOpen_inter_preimage hb.label.isOpen hEo
  have heq : Φ v =ᶠ[𝓝 x] rotatePoint o e v :=
    Filter.eventually_of_mem (hW.mem_nhds hx) fun y hy => flow_eq_rot hb h he hm hy v
  have hyV : rotatePoint o e v x ∈ V := by
    rw [← flow_eq_rot hb h he hm hx v]; exact (act_mem hb h hx.1 v).1
  have key := field_inv hb h hx.1 v
  rw [heq.fderiv_eq, flow_eq_rot hb h he hm hx v, (hasFDerivAt_rotatePoint o e v x).fderiv,
    map_smul, rotateCLM_apply] at key
  set y := rotatePoint o e v x with hy
  have hFx : strengthSq B x ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hb.equilibrium.nonzero x hx.1))
  have hFy : strengthSq B y ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.2 (hb.equilibrium.nonzero y hyV))
  have hn : ((strengthSq B x)⁻¹) ^ 2 * strengthSq B x =
      ((strengthSq B y)⁻¹) ^ 2 * strengthSq B y := by
    have := congrArg (fun z => ‖z‖ ^ 2) key
    simp only [norm_smul, mul_pow, norm_rotateVector he, Real.norm_eq_abs, sq_abs] at this
    exact this
  have e1 : ∀ c : ℝ, c ≠ 0 → (c⁻¹) ^ 2 * c = c⁻¹ := fun c hc => by field_simp
  rw [e1 _ hFx, e1 _ hFy] at hn
  have hF : strengthSq B y = strengthSq B x := (inv_inj.1 hn).symm
  rw [hF] at key
  exact (smul_right_injective E3 (inv_ne_zero hFx) key).symm

end Match

end QS.Translation

open QS QS.Translation in
public theorem QS.SymmetryOfMatch.proof : QS.SymmetryOfMatch := by
  intro V B p s I hb X M N Φ Z h o e he E hE hm
  have hEo := hE.2.1
  refine ⟨fun v => ⟨?_, fun x hx => field_rot hb h he hm hEo hx v, fun t ht => ?_⟩,
    fun v x hx => flow_eq_rot hb h he hm hx v⟩
  · exact image_rot hb h he hm subset_rfl (fun y hy w => sub_mem hb h hy w) v
  · rw [Set.sdiff_empty]
    refine image_rot (S := leaf {y ∈ V | s y ∈ E} s t) hb h he hm (fun y hy => hy.1)
      (fun y hy w => ⟨sub_mem hb h hy.1 w, ?_⟩) v
    exact ((act_mem hb h hy.1.1 w).2).trans hy.2
