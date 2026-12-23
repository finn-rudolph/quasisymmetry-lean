module

public import QS.Proofs.FlatFrontierFixedStable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Selection of samples. If b_r² ψ ≥ 1 and ψ is small, the direction is close to an end of the
compact semicircle. The same constant works for either choice of samples. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows

theorem direction_unit (r : ℝ) : (direction r).1^2 + (direction r).2^2 = 1 := by
  have hb := slopeNorm_pos r
  have he : slopeNorm r ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  change (r / slopeNorm r)^2 + (1 / slopeNorm r)^2 = 1
  field_simp
  linarith

theorem direction_close (r : ℝ) :
    dist (direction r) (1,0) ≤ (direction r).2 ∨
    dist (direction r) (-1,0) ≤ (direction r).2 := by
  have hh : 0 ≤ (direction r).2 := (one_div_pos.mpr (slopeNorm_pos r)).le
  have h := direction_mem r
  have h₁ := h.1.1
  have h₂ := h.1.2
  have h₃ := h.2.2
  have hu := direction_unit r
  simp only [Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg hh,max_le_iff,le_refl,and_true]
  rcases le_total 0 (direction r).1 with hp|hp
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr h₂)]
    nlinarith
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    nlinarith

theorem near_ends {P : Plane × ℝ → Prop}
    (h₁ : ∀ᶠ z in 𝓝 ((1,0),0), P z) (h₂ : ∀ᶠ z in 𝓝 ((-1,0),0), P z) :
    ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1 ≤ slopeNorm r ^ 2 * ψ → P (direction r,ψ) := by
  obtain ⟨a,ha,ha'⟩ := Metric.mem_nhds_iff.mp h₁
  obtain ⟨b,hb,hb'⟩ := Metric.mem_nhds_iff.mp h₂
  let c := min a b
  have hc : 0 < c := lt_min ha hb
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hc),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (sq_pos_of_pos hc))] with ψ hψ h h'
  intro r hr
  have hx : 0 < ψ := hψ
  have hu : (direction r).2 < c := by
    have hg : (direction r).2 ^ 2 ≤ ψ := by
      change (1 / slopeNorm r)^2 ≤ ψ
      rw [div_pow,one_pow,div_le_iff₀ (sq_pos_of_pos (slopeNorm_pos r)),mul_comm]
      exact hr
    exact lt_of_pow_lt_pow_left₀ 2 hc.le (hg.trans_lt h')
  have hd : dist ψ 0 < c := by rwa [Real.dist_eq,sub_zero,abs_of_pos hx]
  rcases direction_close r with hp|hp
  · exact ha' (show (direction r,ψ) ∈ Metric.ball ((1,0),0) a by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact (max_lt (hp.trans_lt hu) hd).trans_le (min_le_left _ _))
  · exact hb' (show (direction r,ψ) ∈ Metric.ball ((-1,0),0) b by
      rw [Metric.mem_ball,Prod.dist_eq]
      exact (max_lt (hp.trans_lt hu) hd).trans_le (min_le_right _ _))

theorem recovery (hJ : IsodynamicJoinGeometry) (hC : FlatFrontierEstimates)
    {d : FlatCollar} (hv : d.Valid) (hjet : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    {ε₀ : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε₀ G) {k : ℤ × ℤ} (hk : d.IsComplement k)
    {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε₀ G k θ γ)
    (n : ℤ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1 ≤ slopeNorm r ^ 2 * ψ →
      ∃ a : Fin 3 → ℝ, Recovers (raw d θ γ a (param r n,ψ)) C := by
  obtain ⟨s⟩ := shell_exists hv hJ hC hjet hG
  obtain ⟨F₁,hr⟩ := strength_rate hv hjet hG
  obtain ⟨C,hC,H⟩ := s.recovery_end hv hG hk hθ hr (p := (1,0))
    (by simp) rfl n
  obtain ⟨D,hD,J⟩ := s.recovery_end hv hG hk hθ hr (p := (-1,0))
    (by simp) rfl n
  refine ⟨max C D,hC.trans_le (le_max_left _ _),?_⟩
  apply near_ends (P := fun z => ∃ a : Fin 3 → ℝ,
    Recovers (raw d θ γ a ((freq n,z.1),z.2)) (max C D))
  · filter_upwards [H] with z hz
    obtain ⟨a,ha⟩ := hz
    exact ⟨a,ha.mono (le_max_left _ _)⟩
  · filter_upwards [J] with z hz
    obtain ⟨a,ha⟩ := hz
    exact ⟨a,ha.mono (le_max_right _ _)⟩

end QS.FlatFixed
