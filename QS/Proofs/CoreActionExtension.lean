module

public import QS.Statements.CoreActionExtension
import QS.Proofs.AxialStrength
import QS.Proofs.RegularActionReverse
import QS.Proofs.CoreActionRatio
import QS.Proofs.CoreActionCongr
import QS.Proofs.CoreActionDense
import QS.Proofs.CoreActionCore
import QS.Proofs.CoreActionSlice
import QS.Proofs.CoreActionExtend
import QS.Proofs.CoreActionNormal
import Mathlib.Analysis.InnerProductSpace.Basic

/-! `CoreActionExtension` from `AxialStrength`.

The given data extend (`exists_core_extension` in `CoreActionExtend`, no orientation chosen).
The pairing `B·K'` is constant and nonzero on `Γ`; if it is negative the extension is
reversed, `ε = -1`. The ratio primitive `ρ` (`exists_core_ratio_primitive`) is the same for
both orientations. Then `core_of_extension` gives the core data and the products, with the
slice theorem `exists_orbitProduct'` (`CoreActionSlice`). -/

open QS QS.CoreAction

public theorem QS.CoreActionExtension.proof : QS.CoreActionExtension := by
  intro U Γ B p s I hF Φ K Ψ A a hR
  obtain ⟨⟨F₀, hax⟩, -⟩ := QS.AxialStrength.proof U Γ B p s I hF Φ K Ψ A a hR
  obtain ⟨N, ρ, R, hN, hΓN, hNU, hρ, hρR⟩ :=
    exists_core_ratio_primitive hF hR
  have hρd : ∀ y ∈ N \ Γ, A (s y) ≠ 0 ∧ fderiv ℝ ρ y = (a (s y) / A (s y)) • fderiv ℝ s y :=
    fun y hy => ⟨(hρR y hy).1, ratio_fderiv hF hN hNU hρR y hy⟩
  obtain ⟨Φ', K', Ψ', hΦ, hK, hΨ, hA, hP⟩ :=
    exists_core_extension U Γ B p s I hF Φ K Ψ A a hR
  have hU := isOpen_solid hF
  have hV := isOpen_diff_core hF
  obtain ⟨-, γ, L, -, hrange, -⟩ := hF.axis
  have hx₀ : γ 0 ∈ Γ := hrange ▸ Set.mem_range_self 0
  by_cases hsign : 0 ≤ angularPairing B K' (γ 0)
  · -- `B·K' > 0` on the core: keep the orientation
    have hR' := IsRegularAngularAction.congr hV hR hΦ hK hΨ
    obtain ⟨A₀, Ψ₀, hD, hPr⟩ := core_of_extension hF hR' hA hP
      (exists_orbitProduct' U Φ' K' hU hA) hN hΓN hNU hρ hρd hx₀ hsign hax
    refine ⟨1, Φ', K', Ψ', F₀, A₀, Ψ₀, Or.inl rfl, fun v y hy => ?_, fun y hy => ?_,
      fun y hy => ?_, ?_, hPr⟩
    · rw [one_mul]; exact hΦ v hy
    · rw [one_smul]; exact hK hy
    · rw [one_smul]; exact hΨ hy
    · rw [one_smul, one_smul]; exact hD
  · -- `B·K' < 0` on the core: reverse
    have hRr := RegularAction.IsRegularAngularAction.reverse hR 0
    have hR' : IsRegularAngularAction (U \ Γ) B s I (fun v => Φ' (-v)) (-K')
        (fun x => 0 - Ψ' x) (-A) (-a) :=
      IsRegularAngularAction.congr hV hRr (fun v y hy => hΦ (-v) hy)
        (fun y hy => show (-K') y = (-K) y by simp [hK hy])
        (fun y hy => show 0 - Ψ' y = 0 - Ψ y by rw [hΨ hy])
    have hA' := RegularAction.IsFreeCircleAction.reverse hA
    have hP' := IsActionPrimitive.reverse hP 0
    have hρd' : ∀ y ∈ N \ Γ, (-A) (s y) ≠ 0 ∧
        fderiv ℝ ρ y = ((-a) (s y) / (-A) (s y)) • fderiv ℝ s y := by
      intro y hy
      obtain ⟨h1, h2⟩ := hρd y hy
      refine ⟨by simpa using h1, ?_⟩
      rw [Pi.neg_apply, Pi.neg_apply, neg_div_neg_eq]
      exact h2
    have hsign' : 0 ≤ angularPairing B (-K') (γ 0) := by
      simp only [angularPairing, Pi.neg_apply, inner_neg_right] at hsign ⊢
      linarith
    obtain ⟨A₀, Ψ₀, hD, hPr⟩ := core_of_extension hF hR' hA' hP'
      (exists_orbitProduct' U _ _ hU hA') hN hΓN hNU hρ hρd' hx₀ hsign' hax
    refine ⟨-1, fun v => Φ' (-v), -K', fun x => 0 - Ψ' x, F₀, A₀, Ψ₀, Or.inr rfl,
      fun v y hy => ?_, fun y hy => ?_, fun y hy => ?_, ?_, hPr⟩
    · simp only [neg_one_mul]; exact hΦ (-v) hy
    · simp [hK hy]
    · simp [hΨ hy]
    · rw [neg_one_smul, neg_one_smul]; exact hD
