module

public import QS.Proofs.FlatFrontierFixedPolynomial
public import QS.Proofs.FlatFrontierFixedReflect
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.LinearCombination

/-! The primitive takes the same value at both turns. On an arc between them and at alignment or a
limiting direction it assumes a different value, as the constant term of the phase derivative
polynomial is nonzero. -/

public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped ContDiff

theorem quad_const {a b c d x y z : ℝ} (hxy : x < y) (hyz : y < z)
    (hx : a*x^2+b*(c*x+d) = 0) (hy : a*y^2+b*(c*y+d) = 0)
    (hz : a*z^2+b*(c*z+d) = 0) : b*d = 0 := by
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hxy.ne)
    (sub_ne_zero.mpr hyz.ne)) (sub_ne_zero.mpr (hxy.trans hyz).ne))
  linear_combination y*z*(y-z)*hx - x*z*(x-z)*hy + x*y*(x-y)*hz

theorem arc_mem {f : ℝ → ℝ} {a b x : ℝ}
    (hf : Continuous f) (h : x ∈ Ioo (f a) (f b)) :
    ∃ t ∈ Ioo (min a b) (max a b), f t = x := by
  have he := intermediate_value_uIcc (a := a) (b := b) hf.continuousOn
  rw [uIcc_of_le (h.1.trans h.2).le] at he
  obtain ⟨t,ht,rfl⟩ := he (Ioo_subset_Icc_self h)
  have hn : t ≠ a := fun e => h.1.ne (congrArg f e.symm)
  have hn' : t ≠ b := fun e => h.2.ne (congrArg f e)
  rw [uIcc] at ht
  rcases le_total a b with hab|hab
  · rw [min_eq_left hab,max_eq_right hab] at ht ⊢
    exact ⟨t,⟨lt_of_le_of_ne ht.1 hn.symm,lt_of_le_of_ne ht.2 hn'⟩,rfl⟩
  · rw [min_eq_right hab,max_eq_left hab] at ht ⊢
    exact ⟨t,⟨lt_of_le_of_ne ht.1 hn'.symm,lt_of_le_of_ne ht.2 hn⟩,rfl⟩

namespace Shell

variable {d : FlatCollar} (s : Shell d) (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

theorem poly_zero_ne {p : Plane} (hp : s.top k p ≠ 0) (F₁ : ℝ) :
    s.poly k p F₁ 0 ≠ 0 := by
  have hg : s.A^2*s.P - 2*s.K*s.F ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp s.gap).symm
  simp only [poly,ne_eq,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  exact mul_ne_zero hp (div_ne_zero (mul_ne_zero s.pairing_ne hg) s.strength_pos.ne')

theorem poly_nonzero {p : Plane} (hp : s.top k p ≠ 0) (F₁ : ℝ) :
    ∃ x ∈ Ioo s.a s.b, s.poly k p F₁ (x*s.F-s.A^2) ≠ 0 := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := exists_between s.interval
  obtain ⟨u,hu,hu'⟩ := exists_between hv
  obtain ⟨w,hw,hw'⟩ := exists_between hv'
  apply s.poly_zero_ne hp F₁
  simp only [poly,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
  have h₁ := sub_lt_sub_right (mul_lt_mul_of_pos_right hu' s.strength_pos) (s.A^2)
  have h₂ := sub_lt_sub_right (mul_lt_mul_of_pos_right hw s.strength_pos) (s.A^2)
  exact quad_const h₁ h₂ (h u ⟨hu,hu'.trans hv'⟩) (h v ⟨hv,hv'⟩) (h w ⟨hv.trans hw,hw'⟩)

include hv hk

theorem zeta_end {p : Plane} (hp : p ≠ 0) (hv' : p.2 = 0) : s.zeta k p ≠ 0 := by
  have h₁ : p.1 ≠ 0 := fun h => hp (Prod.ext h hv')
  rw [zeta,skew,hv',zero_mul,sub_zero]
  exact mul_ne_zero s.strength_pos.ne' (mul_ne_zero (pitchA_ne hv hk hv.frontier.mem) h₁)

theorem top_end {p : Plane} (hp : p ≠ 0) (hv' : p.2 = 0) : s.top k p ≠ 0 := by
  rw [top,hv',zero_mul,zero_add]
  exact mul_ne_zero s.pairing_ne (s.zeta_end hv hk hp hv')

include hG hθ

theorem signal_turns {F₁} (hr : StrengthRate d F₁) (p : Plane) {u v}
    (hu : squareR d u = s.a) (hv' : squareR d v = s.b) :
    signal θ γ p u = signal θ γ p v :=
  primitive_turns hv.length (s.reflect hv ((s.ends _).mpr (Or.inl hu)))
    (s.reflect hv ((s.ends _).mpr (Or.inr hv'))) (s.signal_rate hv hG hk hθ hr p)
    (signal_periodic hv hG hk hθ p)

theorem signal_arc {F₁} (hr : StrengthRate d F₁) {p : Plane} (hp : s.top k p ≠ 0)
    {u v} (hu : squareR d u = s.a) (hv' : squareR d v = s.b) :
    ∃ t ∈ Ioo (min u v) (max u v), signal θ γ p t ≠ signal θ γ p u := by
  obtain ⟨x,hx,H⟩ := s.poly_nonzero hp F₁
  obtain ⟨t,ht,h⟩ := arc_mem (Shell.smooth_x hv).continuous (a := u) (b := v)
    (show x ∈ Ioo (squareR d u) (squareR d v) by rw [hu,hv']; exact hx)
  by_contra! hc
  have ht' : signal θ γ p =ᶠ[𝓝 t] fun _ => signal θ γ p u :=
    by filter_upwards [Ioo_mem_nhds ht.1 ht.2] with z hz using hc z hz
  have h₀ := (s.signal_rate hv hG hk hθ hr p t).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq ht')
  rw [rate,h] at h₀
  exact mul_ne_zero (hv.scaleT_ne (y := (0,0)) (center_box hv))
    (div_ne_zero H (mul_ne_zero (Real.sqrt_pos.mpr
      (div_pos (s.den_pos (Ioo_subset_Icc_self hx)) (s.left.trans hx.1))).ne'
        (pow_ne_zero _ (s.den_pos (Ioo_subset_Icc_self hx)).ne'))) h₀

end Shell
end QS.FlatFixed
