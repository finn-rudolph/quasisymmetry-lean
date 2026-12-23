module

public import QS.Proofs.ParticularAlgState
import QS.Lib.ParticularAlgODE
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The identically zero norm. Real sums of squares eliminate both shifted
coordinates. The remaining three functions k, 1/k, x form a polynomial
system and the Riccati first integral gives algebraicity directly. -/

public section

namespace QS.ParticularAlg

open LaurentSeries TaylorField Pressure PressureRowModel Filter Topology
open scoped ContDiff

variable {d : PressureData} {J : Set ℝ}

theorem zero_components (h : ∀ l ∈ J, d.Gc l = 0) (l : ℝ) (hl : l ∈ J) :
    d.pD l = 0 ∧ d.Yc l = 0 := by
  have h' := (add_eq_zero_iff_of_nonneg (sq_nonneg (d.pD l)) (sq_nonneg (d.Yc l))).mp (h l hl)
  exact ⟨sq_eq_zero_iff.mp h'.1, sq_eq_zero_iff.mp h'.2⟩

theorem analytic_geometry (hr : d.RegularOn J) (hk : AnalyticOnNhd ℝ d.k J)
    (hx : AnalyticOnNhd ℝ d.x J) (hY : AnalyticOnNhd ℝ d.Yc J) :
    d.AnalyticOn J := by
  refine ⟨hk, ?_, ?_⟩
  · have he : d.τ = fun l => d.Yc l - d.profiles.n / d.k l ^ 2 + d.profiles.I₂ := by
      funext l
      simp only [PressureData.Yc, PressureData.kSq]
      ring
    rw [he]
    exact fun l hl => ((hY l hl).sub
      (analyticAt_const.div ((hk l hl).pow 2) (pow_ne_zero 2 (k_ne hr hl)))).add analyticAt_const
  · have he : d.σ = fun l => d.x l / -d.profiles.n := by
      funext l
      exact (mul_div_cancel_left₀ (d.σ l) (neg_ne_zero.mpr hr.transverse)).symm
    rw [he]
    exact fun l hl => (hx l hl).div analyticAt_const (neg_ne_zero.mpr hr.transverse)

private theorem zero_rate_x (hr : d.RegularOn J) (hR : d.RatesOn J)
    (h : ∀ l ∈ J, d.Gc l = 0) {l : ℝ} (hl : l ∈ J) :
    deriv d.x l = -(d.k l)⁻¹ ^ 4 * d.profiles.n ^ 2 + d.profiles.n ^ 2 + d.x l ^ 2 := by
  simpa only [vars, (zero_components h l hl).2, mul_zero, add_zero] using deriv_vars_x hr hR hl

/-- No motion or nonzero derivative assumption is needed in this chart. -/
theorem zero_analytic (hr : d.RegularOn J) (hR : d.RatesOn J)
    (h : ∀ l ∈ J, d.Gc l = 0) : d.AnalyticOn J := by
  let u : Fin 3 → ℝ → ℝ := ![d.k, fun l => (d.k l)⁻¹, d.x]
  have hs : ∀ i, ContDiffOn ℝ ∞ (u i) J := by
    intro i
    fin_cases i
    · exact hr.curvature
    · exact hr.curvature.inv fun _ hl => k_ne hr hl
    · exact contDiffOn_x hr
  have hk : PolyOn u J d.k := .var 0
  have hi : PolyOn u J (fun l => (d.k l)⁻¹) := .var 1
  have hx : PolyOn u J d.x := .var 2
  have hn : PolyOn u J (fun _ => d.profiles.n ^ 2) := .const _
  have hd : ∀ i, PolyOn u J (deriv (u i)) := by
    intro i
    fin_cases i
    · refine (hk.neg.mul hx).congr ?_
      intro l hl
      change -d.k l * d.x l = deriv d.k l
      rw [deriv_k_eq hr hl, (zero_components h l hl).1]
      ring
    · refine (hi.mul hx).congr ?_
      intro l hl
      change (d.k l)⁻¹ * d.x l = deriv (fun t => (d.k t)⁻¹) l
      simpa only [vars, (zero_components h l hl).1, mul_zero, sub_zero] using
        (deriv_vars_ki hr hl).symm
    · exact ((((hi.pow 4).neg.mul hn).add hn).add (hx.pow 2)).congr
        fun _ hl => (zero_rate_x hr hR h hl).symm
  have ha := analytic_polynomial_ode hr.isOpen hs hd
  apply analytic_geometry hr (ha 0) (ha 2)
  intro l hl
  have hz : d.Yc =ᶠ[𝓝 l] fun _ => 0 :=
    eventuallyEq_of_mem (hr.isOpen.mem_nhds hl) fun t ht => (zero_components h t ht).2
  exact analyticAt_const.congr hz.symm

/-- The first integral in the Laurent field, requiring only the two rates. -/
private theorem energy {k x : ℂ⸨X⸩} (n : ℂ)
    (hk : k ≠ 0) (h1 : derivative ℂ k = -k * x)
    (h2 : derivative ℂ x = -k⁻¹ ^ 4 * (algebraMap ℂ ℂ⸨X⸩ n) ^ 2 +
      (algebraMap ℂ ℂ⸨X⸩ n) ^ 2 + x ^ 2) : x ∈ alg k := by
  let a := algebraMap ℂ ℂ⸨X⸩ n
  let E := k ^ 2 * (x ^ 2 + a ^ 2) + k⁻¹ ^ 2 * a ^ 2
  have ha : derivative ℂ a = 0 := by
    unfold a
    rw [LaurentSeries.algebraMap_apply, derivative_C]
  have hE : derivative ℂ E = 0 := by
    change derivative ℂ x = -k⁻¹ ^ 4 * a ^ 2 + a ^ 2 + x ^ 2 at h2
    unfold E
    rw [map_add, derivative_mul, derivative_mul, map_add, derivative_pow k 1, derivative_pow x 1,
      derivative_pow a 1, derivative_pow k⁻¹ 1, derivative_inv hk, ha, h1, h2]
    field_simp
    ring
  have hE' : E ∈ alg k := by
    rw [(derivative_eq_zero_iff E).mp hE, ← LaurentSeries.algebraMap_apply ℂ]
    exact const_mem k _
  have hc : a ^ 2 ∈ alg k := pow_mem (const_mem k n) _
  have hK := pow_mem (self_mem k) 2
  have ht := sub_mem hE' (mul_mem (pow_mem (inv_mem (self_mem k)) 2) hc)
  unfold E at ht
  rw [add_sub_cancel_right] at ht
  have hx := sub_mem (div_mem ht hK) hc
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hk), add_sub_cancel_right] at hx
  exact sq_mem hx

theorem zero_algebraic (hr : d.RegularOn J) (hR : d.RatesOn J)
    (h : ∀ l ∈ J, d.Gc l = 0) {s : ℝ} (hs : s ∈ J) : d.LowerAlgebraicAt s := by
  have hJ := hr.isOpen.mem_nhds hs
  have hc : ∀ f : ℝ → ℝ, (∀ l ∈ J, f l = 0) → taylorAt f s = 0 := by
    intro f hf
    rw [taylor_congr (eventuallyEq_of_mem hJ (g := fun _ => 0) hf), taylor_eq, taylorSeries_zero,
      map_zero]
  have hp := hc d.pD (fun l hl => (zero_components h l hl).1)
  refine lower_of_three hr hs (by rw [hc d.Gc h]; exact zero_mem _)
    (by rw [hp]; exact zero_mem _) ?_
  apply energy (d.profiles.n : ℂ) (taylor_ne_zero (k_ne hr hs))
  · rw [taylor_k_rate hr hs, hp]
    ring
  · have hx : deriv d.x =ᶠ[𝓝 s] fun l =>
        -(d.k l)⁻¹ ^ 4 * d.profiles.n ^ 2 + d.profiles.n ^ 2 + d.x l ^ 2 :=
      eventuallyEq_of_mem hJ fun _ hl => zero_rate_x hr hR h hl
    have hi : ContDiffAt ℝ ∞ (fun l => (d.k l)⁻¹) s := (hr.curvature.contDiffAt hJ).inv (k_ne hr hs)
    have hd := (contDiffOn_x hr).contDiffAt hJ
    have hn : ContDiffAt ℝ ∞ (fun _ => d.profiles.n ^ 2) s := contDiffAt_const
    have hneg : taylorAt (fun l => -(d.k l)⁻¹ ^ 4) s = -(taylorAt d.k s)⁻¹ ^ 4 := by
      rw [← taylor_inv (hr.curvature.contDiffAt hJ) (k_ne hr hs), ← taylor_pow hi,
        taylor_eq, taylorSeries_neg, map_neg, taylor_eq]
    rw [← taylor_deriv, taylor_congr hx, taylor_add ((((hi.pow 4).neg).mul hn).add hn) (hd.pow 2),
      taylor_add (((hi.pow 4).neg).mul hn) hn, taylor_mul (hi.pow 4).neg hn,
      hneg, taylor_const, taylor_pow hd, Complex.ofReal_pow, map_pow]

end QS.ParticularAlg
