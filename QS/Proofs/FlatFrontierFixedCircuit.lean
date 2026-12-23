module

public import QS.Proofs.FlatFrontierFixedBound
import QS.Proofs.FlatFrontierFixedCases
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

/-! Periodic transport at bounded slopes. At fixed nonzero frequency the imaginary part of the
circuit integral of the scalar transport coefficient has nonzero first derivative. This gives
a periodic inverse costing at most one inverse power of the level, even when the multiplier is
one at the join. -/

public section

namespace QS.FlatFixed

open Set Filter Topology MeasureTheory FrontierStrip FlatCollar
open scoped ContDiff

theorem linear_lower {f : ℝ → ℂ} {a : ℂ} (hd : HasDerivAt f a 0) (ha : a ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), c * ψ ≤ ‖f ψ‖ := by
  by_cases h : f 0 = 0
  · have hp := norm_pos_iff.mpr ha
    refine ⟨‖a‖/2, half_pos hp, ?_⟩
    filter_upwards [hd.tendsto_slope_zero_right.norm.eventually
      (lt_mem_nhds (half_lt_self hp)), self_mem_nhdsWithin] with ψ hψ hpos
    have hz : 0 < ψ := hpos
    change ‖a‖/2 < ‖ψ⁻¹ • (f (0+ψ) - f 0)‖ at hψ
    rw [zero_add,h,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hz),
      inv_mul_eq_div] at hψ
    exact (lt_div_iff₀ hz).mp hψ |>.le
  · have hp := norm_pos_iff.mpr h
    refine ⟨1,one_pos,?_⟩
    have hh := (continuousAt_id.eventually_lt hd.continuousAt.norm hp).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0))
    filter_upwards [hh] with ψ hψ
    exact (one_mul ψ).le.trans (le_of_lt hψ)

/-- Differentiation of a full turn at the join only needs smoothness along
the turn. A compact tube supplies the neighbourhood in the parameter. -/
theorem circuit_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : Plane → E} (L : ℝ) (ha : ∀ t : ℝ, ContDiffAt ℝ ∞ a (0,t)) :
    HasDerivAt (fun ψ => ∫ t in (0:ℝ)..L, a (ψ,t))
      (∫ t in (0:ℝ)..L, chartX a (0,t)) 0 := by
  let S := {y : Plane | ContDiffAt ℝ 1 a y}
  have hsub : ({(0:ℝ)} : Set ℝ) ×ˢ uIcc 0 L ⊆ interior S := by
    rintro ⟨x,t⟩ ⟨hx,-⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr
      (((ha t).of_le (show 1 ≤ ∞ by simp)).eventually (by simp))
  obtain ⟨u,v,hu,-,h₀,hv,h⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc isOpen_interior hsub
  let F (ψ t : ℝ) := a (ψ,t)
  have hc : ContDiffOn ℝ 1 (Function.uncurry F) (u ×ˢ uIcc 0 L) := by
    intro y hy
    have hh : ContDiffAt ℝ 1 a y := interior_subset (h ⟨hy.1,hv hy.2⟩)
    exact hh.contDiffWithinAt
  have hd := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
    (hu.mem_nhds (h₀ rfl)) hc).hasDerivAt
  have hi : IntervalIntegrable (fun t => fderiv ℝ (fun x => F x t) 0) volume 0 L := by
    have hs : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (Function.uncurry F) (u ×ˢ uIcc 0 L) := by
      simpa using hc
    exact ((hs.fderiv_left hu).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn (fun t ht => ⟨h₀ rfl,ht⟩)).intervalIntegrable
  rw [ContinuousLinearMap.intervalIntegral_apply hi] at hd
  exact hd

/-- The nonzero shear criterion is stated in terms of just the imaginary part. -/
@[expose] def CircuitShear (L : ℝ) (a : Field) : Prop :=
  (∫ m in (0:ℝ)..L, (chartX a (0,m)).im) ≠ 0

theorem circuit_gap {ε L : ℝ} {a : Field} (hε : 0 < ε)
    (ha : SmoothPeriod ε L a) (hs : CircuitShear L a) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ),
      c * ψ ≤ ‖1 - Complex.exp (∫ m in (0:ℝ)..L, a (ψ,m))‖ := by
  have hd := circuit_deriv L (a := a) (fun m => ha.smooth (0,m) ⟨le_rfl,hε.le⟩)
  have hi : Continuous (fun t => chartX a (0,t)) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((ha.lift.X hε).smooth (0,t) ⟨le_rfl,hε.le⟩).continuousAt.comp
      (f := fun z => ((0:ℝ),z)) (by fun_prop)
  have hn : (∫ m in (0:ℝ)..L, chartX a (0,m)) ≠ 0 := by
    intro h
    have e := Complex.imCLM.intervalIntegral_comp_comm (hi.intervalIntegrable (μ := volume) 0 L)
    rw [h,map_zero] at e
    exact hs e
  exact linear_lower (hd.cexp.const_sub 1)
    (neg_ne_zero.mpr (mul_ne_zero (Complex.exp_ne_zero _) hn))

/-- Uniform real and imaginary parts of the coefficient suffice. -/
theorem periodic_inverse {L B c : ℝ} (hL : 0 < L) (hB : 0 < B) (hc : 0 < c) :
    ∃ D : ℝ, 0 < D ∧ ∀ ψ ∈ Ioc (0:ℝ) 1, ∀ (a f : ℝ → ℂ) (G : ℝ),
      Continuous a → (∀ t, ‖a t‖ ≤ B) →
      c * ψ ≤ ‖1 - Complex.exp (∫ t in (0:ℝ)..L, a t)‖ →
      Function.Periodic f L → (∀ t, DifferentiableAt ℝ f t) →
      (∀ t, ‖deriv f t - a t * f t‖ ≤ G) →
      ∀ m, ‖f m‖ ≤ D * (ψ⁻¹ * G) := by
  let M := Real.exp (B*L)
  have hM : 0 < M := Real.exp_pos _
  let R := M*M*L
  have hR : 0 < R := by unfold R; positivity
  refine ⟨R+M*(R/c),by positivity,?_⟩
  intro ψ hψ a f G ha hb hgap hp hd hg m
  have hG := (norm_nonneg _).trans (hg 0)
  have hψ0 := hψ.1
  let E (u : ℝ) := Complex.exp (∫ t in (0:ℝ)..u, a t)
  have hdE (u : ℝ) : HasDerivAt E (a u * E u) u := by
    rw [mul_comm]
    exact (intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable _ _)
      ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt).cexp
  have hE (u : ℝ) (hu : u ∈ Icc 0 L) : ‖∫ t in (0:ℝ)..u, a t‖ ≤ B*L := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hb t)).trans ?_
    rw [sub_zero,abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left hu.2 hB.le
  have hbE (u : ℝ) (hu : u ∈ Icc 0 L) : ‖E u‖ ≤ M :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (hE _ hu))
  have hiE (u : ℝ) (hu : u ∈ Icc 0 L) : ‖(E u)⁻¹‖ ≤ M := by
    unfold E
    rw [← Complex.exp_neg]
    exact (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by rw [norm_neg]; exact hE _ hu))
  have err (u) (hu : u ∈ Icc 0 L) : ‖f u - E u * f 0‖ ≤ R*G := by
    have hh := FlatFixedCases.integrating_factor (a := a) (f := f) (E := E)
      (g := fun t => deriv f t - a t * f t) (l := L)
      (fun t _ => by rw [add_sub_cancel]; exact (hd t).hasDerivAt)
      (fun t _ => hdE t) (by simp [E]) (fun _ _ => Complex.exp_ne_zero _) hbE hiE
      (fun t _ => hg t) u hu
    exact hh.trans (by unfold R; rw [mul_right_comm _ L]; gcongr; exact hu.2)
  have hf0 : ‖f 0‖ ≤ (R/c) * (ψ⁻¹ * G) := by
    have hh := err L ⟨hL.le,le_rfl⟩
    have he : f L = f 0 := by simpa using hp 0
    rw [he,← one_sub_mul, norm_mul] at hh
    have hh' : c*ψ*‖f 0‖ ≤ R*G :=
      (mul_le_mul_of_nonneg_right hgap (norm_nonneg _)).trans hh
    calc ‖f 0‖ ≤ R*G/(c*ψ) := (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
      _ = _ := by field_simp
  obtain ⟨t,ht,he⟩ := hp.exists_mem_Ico₀ hL m
  have ht' := Ico_subset_Icc_self ht
  rw [he,add_mul,mul_assoc M]
  refine (norm_le_norm_sub_add (f t) (E t * f 0)).trans
    (add_le_add ((err _ ht').trans ?_) ?_)
  · exact mul_le_mul_of_nonneg_left (le_inv_mul_iff₀ hψ0 |>.mpr
      (mul_le_of_le_one_left hG hψ.2)) hR.le
  · rw [norm_mul]
    exact mul_le_mul (hbE _ ht') hf0 (norm_nonneg _) hM.le

theorem Est.transport {ε L : ℝ} {P : Budget} {a f : Field} (hε : 0 < ε) (hL : 0 < L)
    (ha : SmoothPeriod ε L a) (hf : SmoothPeriod ε L f) (hs : CircuitShear L a)
    (hg : Est P (dm f - a*f)) : Est (loss P) f := by
  obtain ⟨B,hB,hb⟩ := ha.bound hL
  obtain ⟨c,hc,hgap⟩ := circuit_gap hε ha hs
  obtain ⟨D,hD,hi⟩ := periodic_inverse hL hB hc
  obtain ⟨C,hC,hg⟩ := hg
  refine ⟨D*C,by positivity,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε,Ioc_mem_nhdsGT one_pos,hgap,hg] with ψ hψ h1 hgp he
  intro K hK m
  have hh : ψ ∈ Icc 0 ε := ⟨hψ.1.le,hψ.2⟩
  have sm {g : Field} (h : SmoothPeriod ε L g) (m) : ContDiffAt ℝ ∞ (fun t => g (ψ,t)) m :=
    (h.smooth (ψ,m) hh).comp m (contDiffAt_const.prodMk contDiffAt_id)
  have h := hi ψ h1 (fun t => a (ψ,t)) (fun t => f (ψ,t)) (C * (ψ*K))
    (continuous_iff_continuousAt.mpr fun t => (sm ha t).continuousAt)
    (hb ψ hh) hgp (hf.periodic hh) (fun t => (sm hf t).differentiableAt (by simp))
    (he (ψ*K) hK) m
  convert h using 1
  have hne := h1.1.ne'
  field_simp

end QS.FlatFixed
