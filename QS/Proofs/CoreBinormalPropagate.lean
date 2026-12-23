module

public import QS.Proofs.CoreBinormalMotion
public import QS.Proofs.CoreBinormalLimit
import QS.Proofs.CoreVariationRows
import QS.Proofs.CoreVariationLaplace

/-! Propagation and periodicity in `BinormalKernelRotation`.

The scalar `mainCoeff` uses the inward radial field and the fixed unit axis. Its normalized
limit is the same as that of `topCoeff`. We use a skew correction to cancel the pressure
derivative and a maximum on compact sublevels to prove smallness of the coefficient of V. The
transverse estimate and a second maximum reduce U to DH = 0. There the generator is a bounded
multiple of B plus a small multiple of B × ∇H. Apply Rolle to the fifth spatial derivative of
the periodic action height. This controls the required component of U. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation

variable {x o e v n : E3} {W Γ U : Set E3} {I : Set ℝ} {X Y B K Z : E3 → E3}
    {p Ψ s f g : E3 → ℝ} {d : ℕ} {P : Scan x} {r c : ℝ} {l : List E3}
variable {Φ : ℝ → E3 → E3} {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ : ℝ}
    {t : ℝ}

theorem top_coefficients_small (H : Regime U Γ s I W B K p Ψ o e r c)
    (hF : IsAngularFilling U Γ B p s I) (hC : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (hWU : W ⊆ U) (hrank : ∀ x ∈ Γ, primitiveRank Ψ x = 1) :
    HasSmallTopCoeffs U Γ s I (varU B K o e) (varV B o e) (binormalField B p)
      (normalField B p) := by
  let L := binormalField B p
  let N := normalField B p
  have hX := H.setting.varU_smooth o e
  have hY := H.setting.varV_smooth o e
  have hu : H.tube.Tiny (topCoeff (varU B K o e) L N) := by
    intro x hx P ht
    have j := H.jet hx ht
    have hA := H.axes hx
    have hp := H.plane hx
    have h := (H.formX hx ht).top j.X hX hA.left hA.right hA.lx hA.nx hp.ee hp.nn
    have hz := (main_read j.X hX o e r).unique (H.U_small hF hC hWU hrank x hx P ht)
    rw [hz] at h
    exact h
  have hv : H.tube.Tiny (topCoeff (varV B o e) L N) := by
    intro x hx P ht
    have hA := H.axes hx
    have hp := H.plane hx
    have h := (H.formY hx ht).top (H.jet hx ht).Y hY hA.left hA.right hA.lx hA.nx hp.ee hp.nn
    rw [H.V_zero hx ht] at h
    exact h
  intro η hη
  obtain ⟨t₀, ht₀, hh⟩ := (hu.estimate hη).and (hv.estimate hη)
  refine ⟨t₀, ht₀, ?_⟩
  intro t ht htle M hM y hy
  exact ⟨(hh t ht htle).1 M hM y hy, (hh t ht htle).2 M hM y hy⟩

end QS.CoreBinormal
