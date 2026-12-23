module

public import QS.Lib.SmoothFlowDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! Local `C^n` flows of a smooth field, for every `n`.

`exists_local_flow_contDiff n`: near every point of `Ω`, a smooth field `W` has a local flow
that is `C^n` in time and initial point together. Induction on `n`: the flow of the
variational field `varField W (y, M) = (W y, DW(y) ∘ M)` on `E × (E →L[ℝ] E)` is `C^n` by
induction; its first component, started at `(x, 1)`, is a flow of `W` whose derivative is
given by the second component (`hasFDerivAt_flow`), so it is `C^(n+1)`. The time of existence
may depend on `n`; the continuation along a trajectory (`SmoothFlowGlobal`) removes this
dependence. -/

@[expose] public section

namespace QS.SmoothFlow

open Set Metric
open scoped Topology ContDiff

universe u

/-- The field of the variational system `ẏ = W y`, `Ṁ = DW(y) ∘ M`. -/
noncomputable def varField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : E → E)
    (z : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) :=
  (W z.1, (fderiv ℝ W z.1).comp z.2)

theorem contDiffOn_varField {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω) :
    ContDiffOn ℝ ∞ (varField W) (Ω ×ˢ univ) := by
  have hDW : ContDiffOn ℝ ∞ (fderiv ℝ W) Ω := hW.fderiv_of_isOpen hΩ (by simp)
  have hmaps : MapsTo (fun z : E × (E →L[ℝ] E) => z.1) (Ω ×ˢ univ) Ω := fun z hz => hz.1
  exact (hW.comp contDiffOn_fst hmaps).prodMk
    ((hDW.comp contDiffOn_fst hmaps).clm_comp contDiffOn_snd)

theorem natCast_le_infty (n : ℕ) : ((n : ℕ) : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

/-- **Local `C^n` flows.** -/
theorem exists_local_flow_contDiff (n : ℕ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {Ω : Set E} (hΩ : IsOpen Ω) {W : E → E} (hW : ContDiffOn ℝ ∞ W Ω)
    {p : E} (hp : p ∈ Ω) :
    ∃ ε > 0, ∃ r > 0, ∃ ψ : ℝ × E → E, IsFlow W Ω ψ (-ε) ε (ball p r) ∧
      ContDiffOn ℝ n ψ (Ioo (-ε) ε ×ˢ ball p r) := by
  induction n generalizing E with
  | zero =>
    obtain ⟨ε, hε, r, hr, ψ, hψ, hc⟩ := exists_local_flow hΩ hp
      ((hW.contDiffAt (hΩ.mem_nhds hp)).of_le (WithTop.coe_le_coe.2 le_top))
    refine ⟨ε, hε, r, hr, ψ, hψ, ?_⟩
    rw [Nat.cast_zero]
    exact contDiffOn_zero.mpr hc
  | succ n ih =>
    obtain ⟨ε, hε, r, hr, Ψ, hΨ, hΨn⟩ := ih (E := E × (E →L[ℝ] E)) (hΩ.prod isOpen_univ)
      (contDiffOn_varField hΩ hW) (p := (p, 1)) ⟨hp, trivial⟩
    set ι : ℝ × E → ℝ × (E × (E →L[ℝ] E)) := fun q => (q.1, (q.2, 1)) with hιdef
    have hι : ContDiff ℝ n ι := contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)
    have hball : ∀ x ∈ ball p r, (x, (1 : E →L[ℝ] E)) ∈ ball (p, (1 : E →L[ℝ] E)) r := by
      intro x hx
      rw [mem_ball, Prod.dist_eq, dist_self]
      exact max_lt hx hr
    have hmaps : MapsTo ι (Ioo (-ε) ε ×ˢ ball p r) (Ioo (-ε) ε ×ˢ ball (p, 1) r) := by
      rintro ⟨τ, x⟩ ⟨hτ, hx⟩
      exact ⟨hτ, hball x hx⟩
    set U := Ioo (-ε) ε ×ˢ ball p r with hUdef
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
    set ψ : ℝ × E → E := fun q => (Ψ (ι q)).1 with hψdef
    set M : ℝ × E → E →L[ℝ] E := fun q => (Ψ (ι q)).2 with hMdef
    have hΨι : ContDiffOn ℝ n (fun q => Ψ (ι q)) U := hΨn.comp hι.contDiffOn hmaps
    have hψn : ContDiffOn ℝ n ψ U := hΨι.fst
    have hMn : ContDiffOn ℝ n M U := hΨι.snd
    have hflow : IsFlow W Ω ψ (-ε) ε (ball p r) := by
      intro x hx
      obtain ⟨h0, hd⟩ := hΨ (x, 1) (hball x hx)
      refine ⟨by simp [ψ, ι, h0], fun τ hτ => ⟨(hd τ hτ).1.1, ?_⟩⟩
      have := hasFDerivAt_fst.comp_hasDerivAt τ (hd τ hτ).2
      simpa [ψ, ι, varField, Function.comp_def] using this
    have hvar : IsVariation W ψ M (-ε) ε (ball p r) := by
      intro x hx
      obtain ⟨h0, hd⟩ := hΨ (x, 1) (hball x hx)
      refine ⟨by simp [M, ι, h0], fun τ hτ => ?_⟩
      have := hasFDerivAt_snd.comp_hasDerivAt τ (hd τ hτ).2
      simpa [ψ, M, ι, varField, Function.comp_def] using this
    refine ⟨ε, hε, r, hr, ψ, hflow, ?_⟩
    have hab : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
    have hW1 : ContDiffOn ℝ 1 W Ω := hW.of_le (WithTop.coe_le_coe.2 le_top)
    have hderiv : ∀ q ∈ U,
        HasFDerivAt ψ (((1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ q))).coprod (M q)) q :=
      fun q hq => hasFDerivAt_flow hΩ hW1 isOpen_ball hab hflow hvar hψn.continuousOn
        hMn.continuousOn hq
    rw [Nat.cast_succ]
    refine (contDiffOn_succ_iff_fderiv_of_isOpen hU).mpr
      ⟨fun q hq => (hderiv q hq).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hWψ : ContDiffOn ℝ n (fun q => W (ψ q)) U :=
      (hW.of_le (natCast_le_infty n)).comp hψn (fun q hq => ((hflow q.2 hq.2).2 q.1 hq.1).1)
    have h1 : ContDiffOn ℝ n (fun q => (1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ q))) U :=
      contDiffOn_const.smulRight hWψ
    have hD : ContDiffOn ℝ n
        (fun q => ((1 : ℝ →L[ℝ] ℝ).smulRight (W (ψ q))).coprod (M q)) U := by
      have := (ContinuousLinearMap.coprodEquivL (𝕜 := ℝ) (E := ℝ) (F := E) (G := E) ℝ).contDiff
        |>.comp_contDiffOn (h1.prodMk hMn)
      exact this
    exact hD.congr (fun q hq => (hderiv q hq).fderiv)

end QS.SmoothFlow
