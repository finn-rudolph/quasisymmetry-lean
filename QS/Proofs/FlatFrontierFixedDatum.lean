module

public import QS.Proofs.FlatFrontierFixedLevel
public import QS.Proofs.FlatFrontierFixedRegular
import Mathlib.Tactic.FinCases

/-! The five physical amplitudes of a fixed mode. Take an arbitrary budget that dominates both the
data on a level and the allowed quadratic error. The bound on displaced evaluation pays for
changing to the pulled-back source and then changing back, including the transverse
derivative. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

def datum (d : FlatCollar) (n : ℤ) (δ : ℝ) : Budget :=
  fun ψ K => d.F ψ ^ (2 - δ) ≤ K ∧
    ∀ m : ℝ, ∀ i : Fin 5, ‖d.fieldMode (ampField d i) n (ψ,m)‖ ≤ K

variable {d : FlatCollar} {n : ℤ} {δ : ℝ}

theorem datum_amp (i : Fin 5) : Est (datum d n δ) (d.fieldMode (ampField d i) n) :=
  ⟨1,one_pos,Eventually.of_forall fun _ _ hK m => by rw [one_mul]; exact hK.2 m i⟩

noncomputable def outputs (d : FlatCollar) (n : ℤ) : Option (Fin 5) → Field
  | none => d.fieldMode (uField d) n
  | some i => chartX (d.fieldMode (ampField d i) n)

theorem datum_estimates (hJ₁ : IsodynamicJoinGeometry) (hJ₂ : IsodynamicJoinShear)
    (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hjet : ∀ i, HasFluxStrengthJet d.B d.X d.t₀ i)
    (hn : n ≠ 0) (hδ : δ ∈ Ioo (0:ℝ) (1/2)) :
    ∀ i, Est (loss (datum d n δ)) (outputs d n i) := by
  obtain ⟨ε,G,hG⟩ := FlatFrontierLevel.exists_levelMap hC d hv hjet
  obtain ⟨k,hk⟩ := FlatFrontierComponents.exists_complement hv
  obtain ⟨θ,γ,hθ⟩ := FlatFrontierComponents.exists_angleLift hv hG hk
  let P := datum d n δ
  have hp : Pays d δ P := ⟨hδ,Eventually.of_forall fun _ _ hK => hK.1⟩
  have hσ : Est P (d.fieldMode d.sigmaA n) := datum_amp 4
  have he := pulled_error hv hG hp hn hv.sigma_smooth hG.sigma
  have hs : Est P (d.fieldMode (d.sigmaA ∘ G) n) := by
    simpa only [sub_add_cancel] using he.val.add hσ
  obtain ⟨H,S⟩ := derive_system hv hC hJ₂ hjet hG hk hθ hp hn
    (datum_amp 0) (datum_amp 1) (datum_amp 2) (datum_amp 3) hs
  obtain ⟨hu,hy,hd,he,hp',hx⟩ := level_estimates hJ₁ hJ₂ hC hv hjet hG hk hθ hn S
  have ha := actual hv hG hp hn hv.sigma_smooth hG.sigma
    (allowsX hG.width hv.length Est.lose)
    ⟨⟨H.s.1,hs.lose⟩,xd.regular hG.width H.s.1,hx⟩
  rintro (_|i)
  · exact hu
  fin_cases i
  · exact hy
  · exact hd
  · exact he
  · exact hp'
  · exact ha.2.2

theorem common_bound {ι : Type} [Fintype ι] [Nonempty ι] {P : Budget} {f : ι → Field}
    (h : ∀ i, Est (loss P) (f i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → ∀ m i,
      ‖f i (ψ,m)‖ ≤ C * ψ⁻¹ * K := by
  classical
  choose c hc H using fun i => (h i).unloss
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have he (i) : c i ≤ ∑ j, c j :=
    Finset.single_le_sum (f := c) (fun j _ => (hc j).le) (Finset.mem_univ _)
  refine ⟨∑ j, c j,(hc i₀).trans_le (he i₀),?_⟩
  filter_upwards [Filter.eventually_all.mpr H,self_mem_nhdsWithin] with ψ hs hp
  intro K hK m i
  have hψ : 0 < ψ := hp
  have hx := hs i K hK m
  have hk := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hx)
    (mul_pos (hc i) (inv_pos.mpr hψ))
  exact hx.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (he i) (inv_pos.mpr hψ).le) hk)

end QS.FlatFixed
