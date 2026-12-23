module

public import QS.Proofs.FlatFrontierSlopeValue
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Strict separation of the two leading symbols for every direction,
with either sign of the central pairing. Only two interior radii are used. -/

public section

namespace QS.FrontierShell

open Set FlatCollar FrontierRows FrontierStrip FrontierSeq FrontierMarked

private theorem factor {g ρ F A z a : ℝ} (hg : g ≠ 0) (hr : ρ ≠ 0)
    (he : g ^ 2 = ρ ^ 2 * F - A ^ 2) :
    g⁻¹ ^ 2 * ((ρ ^ 2)⁻¹ * a ^ 2 + (F / (g / ρ) * z + a * (A / (g / ρ) / ρ ^ 2)) ^ 2) =
      F * ((a + A * z) ^ 2 / (g ^ 2) ^ 2 + z ^ 2 / (g ^ 2)) := by
  field_simp
  linear_combination (a ^ 2 + ρ ^ 2 * F * z ^ 2 * (-1)) * he

private theorem strict {x y a b : ℝ} (hx : 0 < x) (hxy : x < y) (hn : a ≠ 0 ∨ b ≠ 0) :
    0 < a ^ 2 / y ^ 2 + b ^ 2 / y ∧
    a ^ 2 / y ^ 2 + b ^ 2 / y < a ^ 2 / x ^ 2 + b ^ 2 / x := by
  have hy := hx.trans hxy
  have h2 := pow_lt_pow_left₀ hxy hx.le (by decide : (2:ℕ) ≠ 0)
  rcases hn with ha | hb
  · exact ⟨by positivity, add_lt_add_of_lt_of_le
      (div_lt_div_of_pos_left (sq_pos_of_ne_zero ha) (by positivity) h2)
      (div_le_div_of_nonneg_left (sq_nonneg _) hx hxy.le)⟩
  · exact ⟨by positivity, add_lt_add_of_le_of_lt
      (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h2.le)
      (div_lt_div_of_pos_left (sq_pos_of_ne_zero hb) hx hxy)⟩

variable {d : FlatCollar} (hv : d.Valid) {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)
    (hC : FlatFrontierEstimates) (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)

include hv hG hk hθ hC hj

theorem value (p : Plane) (m : ℝ) {F : ℝ} (hF : ‖d.B (d.base (0,m))‖ ^ 2 = F) :
    let z := pitchA d d.t₀ * (p.1 - p.2 * pitchQ d k d.t₀)
    let D := ‖gradient d.mean (d.base (0,m))‖ ^ 2
    slopeG d θ γ p (0,m) = F * ((p.2 + d.A 0 * z) ^ 2 / D ^ 2 + z ^ 2 / D) := by
  have he := grad_sq hv hC hj m
  rw [hF] at he
  have hs := slopeC_value hv hG hk hθ p m
  rw [slopeC,sub_eq_iff_eq_add,← (central_frame hv hC hj m).2,hF] at hs
  have hr := regular hv m
  have ha : d.frame.A (d.base (0,m)) = d.A 0 := congrArg d.A (coordinate hv m)
  rw [slopeG,hs,omega,Meridian.pitch,Meridian.L,ha]
  exact factor (norm_ne_zero_iff.mpr (hv.regular.submersion _ hr))
    (hv.regular.rho_pos hr).ne' he

theorem separation (hJ1 : IsodynamicJoinGeometry) {p : Plane} (hp : Direction p) :
    ∃ m₀ m : ℝ, d.frame.t (d.base (0,m₀)) ≠ 0 ∧ d.frame.t (d.base (0,m)) ≠ 0 ∧
      0 < slopeG d θ γ p (0,m₀) ∧ slopeG d θ γ p (0,m) ≠ slopeG d θ γ p (0,m₀) := by
  obtain ⟨_,_,_,F,_,_,_,_,hF,_,hv₀,x₀,a,b,_,_,ha,hb,_,_,_,himg,ht,_⟩ :=
    hJ1 _ _ _ _ _ _ _ _ _ _ _ _ _ hv.frontier hv.below (hj 1)
  have pick (x : ℝ) (hx : x ∈ Ioo a b) :
      ∃ m : ℝ, d.frame.t (d.base (0,m)) ≠ 0 ∧ ‖d.B (d.base (0,m))‖ ^ 2 = F ∧
        d.frame.ρ (d.base (0,m)) ^ 2 = x := by
    obtain ⟨m,hm⟩ := base_radius hv (r := x) (himg.symm ▸ (Ioo_subset_Icc_self hx))
    have hjm := on_join hv m
    refine ⟨m,off_turn hv hC hj m ?_,(hv₀ _ hjm).2.2.2.2.1,hm⟩
    intro he
    rcases (ht _ hjm).1.mp he with h|h
    · exact hx.1.ne (h.symm.trans hm)
    · exact hx.2.ne (hm.symm.trans h)
  obtain ⟨y,hy,hy'⟩ := exists_between (ha.trans hb)
  obtain ⟨x,hx,hxy⟩ := exists_between hy
  obtain ⟨m₀,hm₀,hF₀,h₀⟩ := pick y ⟨hy,hy'⟩
  obtain ⟨m,hm,hF',h⟩ := pick x ⟨hx,hxy.trans hy'⟩
  have hD : ‖gradient d.mean (d.base (0,m))‖ ^ 2 < ‖gradient d.mean (d.base (0,m₀))‖ ^ 2 := by
    rw [grad_sq hv hC hj,grad_sq hv hC hj,hF',hF₀,h,h₀]
    exact sub_lt_sub_right (mul_lt_mul_of_pos_right hxy hF) _
  let z := pitchA d d.t₀ * (p.1 - p.2 * pitchQ d k d.t₀)
  have hn : p.2 + d.A 0 * z ≠ 0 ∨ z ≠ 0 := by
    by_cases hz : z = 0
    · left
      rw [hz,mul_zero,add_zero]
      intro he
      simp only [z,he,zero_mul,sub_zero,mul_eq_zero,
        or_iff_right (pitchA_ne hv hk hv.frontier.mem)] at hz
      have hh := hp.unit
      norm_num [he,hz] at hh
    · exact Or.inr hz
  have H := strict (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr
    (hv.regular.submersion _ (regular hv m)))) hD hn
  refine ⟨m₀,m,hm₀,hm,?_⟩
  rw [value hv hG hk hθ hC hj _ _ hF₀,value hv hG hk hθ hC hj _ _ hF']
  exact ⟨mul_pos hF H.1,(mul_lt_mul_of_pos_left H.2 hF).ne'⟩

end QS.FrontierShell
