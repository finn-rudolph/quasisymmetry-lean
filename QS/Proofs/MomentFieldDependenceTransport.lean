module

public import QS.Proofs.MomentFieldDependenceChart
import QS.Proofs.MomentFieldDependenceCore
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# From a subfield of `K` to the chart

`false_of_subfield`: the data of `IsChart` given for elements of a subfield `F ≤ K` that is
closed under `D`, with Puiseux coefficients on `F` and the dot derivative `D f / D r`, are
contradictory (`IsChart.false` on the field `↥F`). Only coercions are handled here.
-/

@[expose] public section

namespace QS.PeriodicMoment

open QS.MomentField

variable {K κ : Type*} [Field K] [Algebra ℝ K] [Field κ] [Algebra ℝ κ]

theorem ordGe_subtype {F : IntermediateField ℝ K} {ord : K → ℚ} {f : F} {q : ℚ} :
    OrdGe (fun g : F => ord g) f q ↔ OrdGe ord (f : K) q := by
  unfold OrdGe
  simp

theorem isOrder_subtype {F : IntermediateField ℝ K} {ord : K → ℚ} (ho : IsOrder ord) :
    IsOrder (fun g : F => ord g) :=
  ⟨fun a b ha hb => ho.mul a b (by simpa using ha) (by simpa using hb),
    fun a b ha hb hab => ho.add a b (by simpa using ha) (by simpa using hb)
      (by intro h; apply hab; exact_mod_cast h)⟩

/-- Contradiction from the chart data on a subfield. -/
theorem false_of_subfield {F : IntermediateField ℝ K} {ord : K → ℚ} (ho : IsOrder ord)
    {coef : ℚ → F → κ} {δ : κ → κ} (hc : IsSeriesCoef (fun f : F => ord f) coef)
    (hδ : IsRealDeriv δ) {D : K → K} (hD : IsRealDeriv D) (hDF : ∀ f ∈ F, D f ∈ F)
    {E K₀ σ μ a b : ℝ} {n : ℚ} {I r w Y N e Φ W : K}
    (hI : I ∈ F) (hr : r ∈ F) (hw : w ∈ F) (hY : Y ∈ F) (hN : N ∈ F) (he : e ∈ F) (hΦ : Φ ∈ F)
    (hW : W ∈ F) (hDr : D r ≠ 0)
    (hdot : ∀ f (hf : f ∈ F) q, OrdGe ord f q → OrdGe ord (D f / D r) q ∧
      coef q ⟨D f / D r, div_mem (hDF f hf) (hDF r hr)⟩ = δ (coef q ⟨f, hf⟩))
    (hreal : ∀ c : ℝ, c ≠ 0 → ord (algebraMap ℝ K c) = 0)
    (halg : ∀ q f, IsAlgebraic (IntermediateField.adjoin ℝ
      ({coef 0 ⟨I, hI⟩, coef 0 ⟨r, hr⟩} : Set κ)) (coef q f))
    (hI2 : I ^ 2 = -1) (hr0 : r ≠ 0) (hro : ord r = 0)
    (hw_eq : w = 4 * (algebraMap ℝ K E - r)) (hw0 : w ≠ 0) (hwo : ord w = 0)
    (hNsq : N ^ 2 + Y ^ 2 = 4 * w ^ 2 * r) (he_eq : e * (w ^ 2 * N) = -4 * (Y + I * N))
    (hA : D (-I * N * r * (D (D Y / D r) / D r)) / D r * N = 64 * I * Φ)
    (hJ : D ((algebraMap ℝ K K₀ + -I * N * r * (D (D Y / D r) / D r) +
        D Y / D r * (Y - r * (D Y / D r)) + algebraMap ℝ K σ * (Y - r * (D Y / D r)) +
        algebraMap ℝ K μ * r * (D Y / D r)) / w) / D r * N =
      -64 * W + I * e * (-I * N * r * (D (D Y / D r) / D r)) * N)
    (hn : 0 < n) (hΦo : OrdGe ord Φ (1 - n)) (hWo : OrdGe ord W (-n))
    (hWc : coef (-n) ⟨W, hW⟩ = algebraMap ℝ κ a + algebraMap ℝ κ b * coef 0 ⟨r, hr⟩)
    (hb : b ≠ 0) (hY0 : Y ≠ 0) (hYo : ord Y < 0)
    (hsign : coef (ord Y) ⟨N, hN⟩ = coef 0 ⟨I, hI⟩ * coef (ord Y) ⟨Y, hY⟩) : False := by
  let d : F → F := fun f => ⟨D f / D r, div_mem (hDF f f.2) (hDF r hr)⟩
  have hd : ∀ f : F, (d f : K) = D f / D r := fun f => rfl
  have hdR : IsRealDeriv d :=
    ⟨fun f g => Subtype.ext (by
        show D ((f : K) + g) / D r = D f / D r + D g / D r
        rw [hD.add, add_div]),
      fun f g => Subtype.ext (by
        show D ((f : K) * g) / D r = D f / D r * g + f * (D g / D r)
        rw [hD.mul]
        ring),
      fun c => Subtype.ext (by
        show D (algebraMap ℝ K c) / D r = 0
        rw [hD.const, zero_div])⟩
  have h4 : ((4 : F) : K) = 4 := by
    have := IntermediateField.coe_algebraMap_apply (S := F) (4 : ℝ)
    rwa [map_ofNat, map_ofNat] at this
  have h64 : ((64 : F) : K) = 64 := by
    have := IntermediateField.coe_algebraMap_apply (S := F) (64 : ℝ)
    rwa [map_ofNat, map_ofNat] at this
  have hdot' : IsDotCoef (fun f : F => ord f) coef δ d :=
    ⟨hdR, fun f q hf => ordGe_subtype.mpr (hdot f f.2 q (ordGe_subtype.mp hf)).1,
      fun f q hf => (hdot f f.2 q (ordGe_subtype.mp hf)).2⟩
  have hX : IsChart (fun f : F => ord f) coef δ d E K₀ σ μ a b n ⟨I, hI⟩ ⟨r, hr⟩ ⟨w, hw⟩
      ⟨Y, hY⟩ ⟨N, hN⟩ ⟨e, he⟩ ⟨Φ, hΦ⟩ ⟨W, hW⟩ :=
    { ho := isOrder_subtype ho
      hc := hc
      hδ := hδ
      dot := hdot'
      real := fun c hc0 => hreal c hc0
      alg := halg
      I_sq := Subtype.ext (by simpa using hI2)
      r_ne := fun h => hr0 (congrArg Subtype.val h)
      r_ord := hro
      d_r := Subtype.ext (by simp [hd, div_self hDr])
      w_eq := Subtype.ext (by simpa [h4] using hw_eq)
      w_ne := fun h => hw0 (congrArg Subtype.val h)
      w_ord := hwo
      N_sq := Subtype.ext (by simpa [h4] using hNsq)
      e_eq := Subtype.ext (by simpa [h4] using he_eq)
      A_eq := Subtype.ext (by simpa [chartA, hd, h64] using hA)
      J_eq := Subtype.ext (by simpa [chartJ, chartA, hd, h64] using hJ)
      n_pos := hn
      Φ_ge := ordGe_subtype.mpr hΦo
      W_ge := ordGe_subtype.mpr hWo
      W_coef := hWc
      b_ne := hb
      Y_ne := fun h => hY0 (congrArg Subtype.val h)
      Y_neg := hYo
      sign := hsign }
  exact hX.false (hL := charZero_of_injective_algebraMap (algebraMap ℝ F).injective)
    (hκ := charZero_of_injective_algebraMap (algebraMap ℝ κ).injective)

end QS.PeriodicMoment
