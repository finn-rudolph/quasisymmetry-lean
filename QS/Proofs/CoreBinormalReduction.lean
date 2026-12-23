module

public import QS.Proofs.CoreBinormalSelected
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! It suffices to control the main coefficient on DH = 0. The same
sublevel comparison as for lower jets applies in direction B × ∇H. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem Regime.reduce (H : Regime U Γ s I W B K p Ψ o e r c)
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hWU : W ⊆ U) (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1)
    (hzero : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in H.tube.small,
      ∀ m, Tube.scale (varU B K o e) (varV B o e) (inside U Γ s t) m →
        ∀ y ∈ inside U Γ s t, driftH B p y = 0 →
          |m * mainCoeff o e r (varU B K o e) y| ≤ ε) :
    H.tube.Tiny (mainCoeff o e r (varU B K o e)) := by
  apply Tube.tiny_of_uniform
  intro ε hε
  obtain ⟨σ, hσ, -, hl⟩ := signed_inside hF hC hrank
  let b := signed Ψ Ψ₀ σ
  let Z := rawL B p
  let E := mainCoeff o e r (varU B K o e)
  have hS := H.setting
  have hW := hS.isOpen
  have hΨ := hC.extended.primitive.smooth.mono hWU
  have hb : ContDiffOn ℝ ∞ b W := signed_smooth hΨ
  have hE : ContDiffOn ℝ ∞ E W := main_smooth hW (hS.varU_smooth o e) o e r
  have hpos (x) (hx : x ∈ Γ) : 0 < fderiv ℝ (height o e) x (Z x) := by
    have hc := H.pos
    have hr := H.circle.2.1
    unfold Z
    rw [height_d, rawL_core (H.frame x hx) H.circle hx, real_inner_smul_right, (H.plane hx).ee]
    positivity
  obtain ⟨M, hM, hbound⟩ := H.L_bound.uniform
  let η := ε / 2 / M
  have hη : 0 < η := div_pos (half_pos hε) hM
  obtain ⟨C, hc⟩ := admits_barrier (A := fun _ => 1) (compact_circle H.circle) hW H.incl hb
    (height_smooth o e).contDiffOn (rawL_smooth hS).continuousOn continuousOn_const
    (fun _ hx => height_core H.circle hx) hpos hη
  filter_upwards [H.tube.levels, H.tube.near hl, H.tube.near hc, hbound,
    H.tube.near (hW.mem_nhdsSet.mpr H.incl), hzero _ (half_pos hε)]
    with t ht ht' hc hbound hsub hz m hm x hx
  have hd (y) (hy : y ∈ inside U Γ s t) := differentiableAt_of_contDiffOn hW hE (hsub y hy)
  obtain ⟨y, hy, h0, hle⟩ := compare_zero (g := fun z => m * E z) (H.tube.compact t ht)
    (canDescend_inside ht' Z) hM hc (fun y hy => (hd y hy).const_mul m) (by
      intro y hy
      rw [fderiv_const_mul (hd y hy), smul_apply, smul_eq_mul, fderiv_eq_dirB, one_mul]
      exact hbound m hm y hy) hx
  rw [signed_d (differentiableAt_of_contDiffOn hW hΨ (hsub y hy))] at h0
  have hdy := selected_of_normal hS (hsub y hy) (hC.extended.primitive.gradient_eq y
    (hWU (hsub y hy))) ((mul_eq_zero.mp h0).resolve_left hσ)
  refine hle.trans ?_
  rw [show η * M = ε / 2 from div_mul_cancel₀ _ hM.ne']
  exact (add_le_add_left (hz m hm y hy hdy) _).trans (by linarith)

end QS.CoreBinormal
