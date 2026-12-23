module

public import QS.Proofs.FlatFrontierCentralBlock
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith

/-! Uniform invertibility of the matrix with the last four rows normalized before passing to the
limit. No bounds on the variation of the direction of (Ld,Lu) are needed. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set Filter Topology FlatCollar FrontierStrip FlatFixed

theorem tube {E : Type} [TopologicalSpace E] {S : Set E} (hc : IsCompact S)
    {p : ℝ × E → Prop} (hp : ∀ a ∈ S, ∀ᶠ z in 𝓝 ((0:ℝ),a), p z) :
    ∃ δ > 0, ∀ x ∈ Icc 0 δ, ∀ a ∈ S, p (x,a) := by
  have hs : ({0} : Set ℝ) ×ˢ S ⊆ interior {y | p y} := by
    rintro ⟨x,m⟩ ⟨hx,hm⟩
    change x = 0 at hx
    subst x
    exact mem_interior_iff_mem_nhds.mpr (hp m hm)
  obtain ⟨U,V,ho,_,hU,hV,h⟩ := generalized_tube_lemma isCompact_singleton hc isOpen_interior hs
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hU rfl))
  refine ⟨δ/2,half_pos hδ,fun x hx m hm => interior_subset (h ⟨hd ?_,hV hm⟩)⟩
  rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs,abs_of_nonneg hx.1]
  exact hx.2.trans_lt (half_lt_self hδ)

theorem tube_lower {E : Type} [TopologicalSpace E] {S : Set E} (hc : IsCompact S)
    {f : ℝ × E → ℝ} (hf : ∀ a ∈ S, ContinuousAt f (0,a)) (hp : ∀ a ∈ S, 0 < f (0,a)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∃ η > 0, ∀ x ∈ Icc 0 η, ∀ a ∈ S, 1 ≤ K * f (x,a) := by
  have h : ContinuousOn (fun a => (f (0,a))⁻¹) S :=
    fun a ha => (((hf a ha).comp (f := fun z => ((0:ℝ),z))
      (continuousAt_const.prodMk continuousAt_id)).inv₀ (hp a ha).ne').continuousWithinAt
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn h
  let K := max 1 C
  have hk : 1 ≤ K := le_max_left _ _
  have hl (a) (ha : a ∈ S) : 1 ≤ K * f (0,a) := by
    have hu := hC a ha
    rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hp a ha)),← one_div,div_le_iff₀ (hp a ha)] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hp a ha).le)
  refine ⟨2*K,by linarith,?_⟩
  apply tube hc (p := fun z => 1 ≤ 2*K * f z)
  intro a ha
  have ht : ContinuousAt (fun z => 2*K * f z) (0,a) := continuousAt_const.mul (hf a ha)
  exact ht.eventually (le_mem_nhds (show 1 < 2*K * f (0,a) by linarith [hl a ha]))

abbrev Mat := Vec →ₗ[ℂ] Vec

theorem uniform_inverse {d : FlatCollar} (hv : d.Valid) (s : Shell d)
    {M : Plane → Plane → Mat}
    (hc : ∀ m p v, ContinuousAt (fun z : ℝ × ℝ × Plane × Vec =>
      M (z.1,z.2.1) z.2.2.1 z.2.2.2) (0,m,p,v))
    (h0 : ∀ m p, Central d m p (M (0,m) p)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ η > 0, ∀ x ∈ Icc 0 η, ∀ m ∈ Icc 0 d.L, ∀ p : Plane, ‖p‖ = 1 →
      ∀ v, ‖v‖ ≤ C * ‖M (x,m) p v‖ := by
  let K := Icc 0 d.L ×ˢ (Metric.sphere (0:Plane) 1 ×ˢ Metric.sphere (0:Vec) 1)
  have hk : IsCompact K :=
    isCompact_Icc.prod ((isCompact_sphere _ _).prod (isCompact_sphere _ _))
  let f (z : ℝ × ℝ × Plane × Vec) := ‖M (z.1,z.2.1) z.2.2.1 z.2.2.2‖
  have hp (a : ℝ × Plane × Vec) (ha : a ∈ K) : 0 < f (0,a) := by
    obtain ⟨m,p,v⟩ := a
    change 0 < ‖M (0,m) p v‖
    have h₁ : ‖p‖ = 1 := by simpa [Metric.mem_sphere] using ha.2.1
    have h₂ : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using ha.2.2
    have hne : p ≠ 0 := norm_pos_iff.mp (by rw [h₁]; norm_num)
    exact norm_pos_iff.mpr fun h => (norm_pos_iff.mp (by rw [h₂]; norm_num) : v ≠ 0)
      (central_injective hv s hne m (h0 m p) h)
  obtain ⟨C,hC,η,hη,h⟩ := tube_lower hk (f := f) (fun a _ => (hc _ _ _).norm) hp
  refine ⟨C,hC,η,hη,fun x hx m hm p h₁ v => ?_⟩
  by_cases hv' : v = 0
  · simp [hv']
  have hn := norm_pos_iff.mpr hv'
  let u := (‖v‖ : ℂ)⁻¹ • v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hn.le,inv_mul_cancel₀ hn.ne']
  have he : 1 ≤ C * ‖M (x,m) p u‖ := h x hx (m,p,u)
    ⟨hm,by simpa [Metric.mem_sphere] using h₁,by simpa [Metric.mem_sphere] using hu⟩
  unfold u at he
  rw [map_smul,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hn.le,
    mul_left_comm,← div_eq_inv_mul,le_div_iff₀ hn,one_mul] at he
  exact he

end QS.FrontierOrbit
