module

public import QS.Statements.FamilyTranslation
import QS.Proofs.FamilyTranslationBasic
import QS.Proofs.RegularActionLeaf
import QS.Proofs.AngularDefectFlow
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Existence of a family translation (`statements/FamilyTranslation.md`).

Choose base angles `U x` with `X_{s x}(U x) = x` and put `Φ_v x = X_{s x}(U x + v k)`,
`Z = W(A(s), a(s))` with `k = (N, M)`. Smoothness of `Φ` follows from
`JointBoozer.contDiffOn_orbit`, stated for an arbitrary vector `k`. Freeness follows from
Bézout's identity for the coprime pair (`RegularAction.sameAngle_pair_iff`). The lemmas of
`FamilyTranslationBasic` hold for every translation. -/

namespace QS.Translation

open scoped ContDiff Topology
open Filter JointBoozer RegularAction

open Classical in
/-- The constructed action: translation by `v (N, M)` in the family's chart of the leaf. -/
noncomputable def act (V : Set E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ)
    (U : E3 → ℝ × ℝ) (v : ℝ) (x : E3) : E3 :=
  if x ∈ V then X (s x) (U x + v • ((N : ℝ), (M : ℝ))) else x

/-- The constructed generator `W(A(s), a(s))`. -/
noncomputable def gen (B : E3 → E3) (s : E3 → ℝ) (X : ℝ → ℝ × ℝ → E3) (M N : ℤ) (x : E3) :
    E3 :=
  frameField B s (pairProf B X M N (s x)) (speedProf B s X M N (s x)) x

variable {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {X : ℝ → ℝ × ℝ → E3}
  {M N : ℤ} {U : E3 → ℝ × ℝ}

theorem act_of_mem {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N U v x = X (s x) (U x + v • ((N : ℝ), (M : ℝ))) := by
  simp [act, hx]

section Construction

variable (hb : IsRegularBand V B p s I) (hX : IsJointFamily V B s I X)
  (hU : ∀ x ∈ V, X (s x) (U x) = x)
include hb hX hU

omit hb in
theorem act_chart {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) (v : ℝ) :
    act V s X M N U v (X t u) = X t (u + v • ((N : ℝ), (M : ℝ))) := by
  obtain ⟨hV, hs⟩ := chart_mem (hX.chart t ht) u
  rw [act_of_mem hV, hs]
  have hb' := hU _ hV
  rw [hs] at hb'
  exact chart_eq_add (hX.chart t ht) hb' _

omit hU in
theorem act_mem_V {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N U v x ∈ V ∧ s (act V s X M N U v x) = s x := by
  rw [act_of_mem hx]; exact chart_mem (hX.chart _ (mem_I hb hx)) _

omit hb hX in
theorem act_zero {x : E3} (hx : x ∈ V) : act V s X M N U 0 x = x := by
  rw [act_of_mem hx, zero_smul, add_zero, hU x hx]

theorem act_add {x : E3} (hx : x ∈ V) (v w : ℝ) :
    act V s X M N U (v + w) x = act V s X M N U v (act V s X M N U w x) := by
  rw [act_of_mem hx w, act_chart hX hU (mem_I hb hx), act_of_mem hx]
  congr 1
  rw [add_smul]; abel

theorem act_image (v : ℝ) : act V s X M N U v '' V = V := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (act_mem_V hb hX hx v).1
  · intro hy
    refine ⟨act V s X M N U (-v) y, (act_mem_V hb hX hy (-v)).1, ?_⟩
    rw [← act_add hb hX hU hy, add_neg_cancel, act_zero hU hy]

theorem act_free (hc : Nat.Coprime M.natAbs N.natAbs) {x : E3} (hx : x ∈ V) (v : ℝ) :
    act V s X M N U v x = x ↔ SameAngle v 0 := by
  have ht := mem_I hb hx
  have e : act V s X M N U v x = x ↔
      X (s x) (U x + v • ((N : ℝ), (M : ℝ))) = X (s x) (U x) := by
    rw [act_of_mem hx, hU x hx]
  have h1 := sameAngle_pair_iff hc (Or.inl rfl : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1) v
  simp only [one_mul] at h1
  rw [e, (hX.chart _ ht).fibers, ← h1]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    sameAngle_add_iff]

omit hU in
theorem gen_chart {t : ℝ} (ht : t ∈ I) (u : ℝ × ℝ) :
    gen B s X M N (X t u) = fderiv ℝ (X t) u ((N : ℝ), (M : ℝ)) := by
  rw [chart_fderiv_val (frameHyp_of_band hb) (hX.chart t ht)]
  simp only [gen, pairProf, speedProf, (chart_mem (hX.chart t ht) u).2]

omit hU in
theorem act_velocity {x : E3} (hx : x ∈ V) (v : ℝ) :
    HasDerivAt (fun w => act V s X M N U w x) (gen B s X M N (act V s X M N U v x)) v := by
  have ht := mem_I hb hx
  have he : (fun w => act V s X M N U w x) =
      fun w => X (s x) (U x + w • ((N : ℝ), (M : ℝ))) := funext fun w => act_of_mem hx w
  rw [he, act_of_mem hx, gen_chart hb hX ht]
  have hl : HasDerivAt (fun w : ℝ => U x + w • ((N : ℝ), (M : ℝ))) ((N : ℝ), (M : ℝ)) v := by
    simpa using ((hasDerivAt_id v).smul_const ((N : ℝ), (M : ℝ))).const_add (U x)
  exact ((chart_differentiable (hX.chart _ ht)) _).hasFDerivAt.comp_hasDerivAt v hl

theorem act_smooth :
    ContDiffOn ℝ ∞ (Function.uncurry (act V s X M N U)) (Set.univ ×ˢ V) := by
  have h := contDiffOn_orbit (frameHyp_of_band hb) hb.label.interval_open hX
    ((N : ℝ), (M : ℝ)) (Φ := act V s X M N U) (fun t ht u v => act_chart hX hU ht u v)
  refine h.mono ?_
  rintro ⟨v, x⟩ ⟨-, hx⟩
  exact ⟨trivial, hx, mem_I hb hx⟩

omit hU in
theorem gen_contDiffOn : ContDiffOn ℝ ∞ (gen B s X M N) V := by
  have hF := frameHyp_of_band hb
  intro x hx
  have hsx := hF.contDiffAt_label hx
  have hIx : I ∈ 𝓝 (s x) := hb.label.interval_open.mem_nhds (mem_I hb hx)
  exact (contDiffAt_frameField_fun (hF.contDiffAt_field hx) hsx (hF.nonzero x hx)
    (((contDiffOn_pairProf hb hX).contDiffAt hIx).comp x hsx)
    (((contDiffOn_speedProf hb hX).contDiffAt hIx).comp x hsx)).contDiffWithinAt

omit hU in
theorem gen_ne_zero (hc : Nat.Coprime M.natAbs N.natAbs) {x : E3} (hx : x ∈ V) :
    gen B s X M N x ≠ 0 :=
  frameField_ne_zero (hb.equilibrium.nonzero x hx) (hb.label.tangent x hx)
    (hb.label.regular x hx) (prof_ne hb hX hc (mem_I hb hx))

/-- Existence of a smooth family translation. -/
theorem isFamilyTranslation (hc : Nat.Coprime M.natAbs N.natAbs) :
    IsFamilyTranslation V B s I X M N (act V s X M N U) (gen B s X M N) where
  family := hX
  coprime := hc
  action :=
    { smooth := act_smooth hb hX hU
      generator_smooth := gen_contDiffOn hb hX
      nonzero := fun x hx => gen_ne_zero hb hX hc hx
      image_eq := act_image hb hX hU
      zero := fun x hx => act_zero hU hx
      add := fun x hx v w => act_add hb hX hU hx v w
      free := fun x hx v => act_free hb hX hU hc hx v
      velocity := fun x hx v => act_velocity hb hX hx v }
  orbit := fun t ht u => by
    simp only [one_smul]
    exact ⟨gen_chart hb hX ht u, fun v => act_chart hX hU ht u v⟩

end Construction

end QS.Translation

open QS QS.Translation in
public theorem QS.FamilyTranslation.proof : QS.FamilyTranslation := by
  intro V B p s I hb X hX M N hc
  refine ⟨?_, fun Φ Z h => ?_⟩
  · have hbase : ∀ x ∈ V, ∃ u : ℝ × ℝ, X (s x) u = x := by
      intro x hx
      have : x ∈ Set.range (X (s x)) := by
        rw [(hX.chart _ (mem_I hb hx)).range_eq]; exact ⟨hx, rfl⟩
      exact this
    choose! U hU using hbase
    exact ⟨_, _, isFamilyTranslation hb hX hU hc⟩
  · intro F Y
    refine ⟨fun x hx v => ⟨(act_mem hb h hx v).2, tangent hb h hx, field_inv hb h hx v,
      det_eq hb h hx v⟩, pairProf B X M N, speedProf B s X M N, contDiffOn_pairProf hb hX,
      contDiffOn_speedProf hb hX, fun x hx => ⟨pairing_eq hb h hx, cross_eq hb h hx⟩,
      fun t ht => ?_⟩
    rcases prof_ne hb hX hc ht with h1 | h1 <;> positivity
