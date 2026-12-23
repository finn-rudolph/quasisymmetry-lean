module

public import QS.Proofs.FlatFrontierFixedTurns
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-! The observations at the two turns and at an interior point have rank three. Applies both to
alignment and the two ends of the closed semicircle. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology Meridian FlatCollar FrontierStrip FrontierRows FrontierMarked
open scoped Matrix

abbrev Three := Matrix (Fin 3) (Fin 3) ℂ

noncomputable section

def sampleRow (g j : ℝ) : RowV := ![(g : ℂ) + (j : ℂ)^2,-2*(j : ℂ),1]

def samples (d : FlatCollar) (θ γ : Plane → ℝ) (p : Plane) (a : Fin 3 → ℝ) : Three :=
  Matrix.of fun i => sampleRow (slopeG d θ γ p (0,a i))
    (signal θ γ p (a i) - signal θ γ p (a 0))

end

theorem samples_det (d : FlatCollar) (θ γ : Plane → ℝ) (p : Plane) (u v t : ℝ)
    (huv : signal θ γ p u = signal θ γ p v) :
    (samples d θ γ p ![u,v,t]).det =
      2 * ((signal θ γ p t - signal θ γ p u : ℝ) : ℂ) *
        ((slopeG d θ γ p (0,u) - slopeG d θ γ p (0,v) : ℝ) : ℂ) := by
  simp [samples,sampleRow,Matrix.det_fin_three,← huv]
  ring

namespace Shell

variable {d : FlatCollar} (s : Shell d) (hv : d.Valid)
    {ε : ℝ} {G : E3 → E3} (hG : d.IsLevelMap ε G)
    {k : ℤ × ℤ} (hk : d.IsComplement k) {θ γ : Plane → ℝ} (hθ : d.IsAngleLift ε G k θ γ)

include hv hG hk hθ

theorem samples_rank {F₁} (hr : StrengthRate d F₁) {p : Plane}
    (hp : s.top k p ≠ 0) : ∃ a : Fin 3 → ℝ, (samples d θ γ p a).det ≠ 0 := by
  obtain ⟨u,hu⟩ : ∃ u, squareR d u = s.a := by
    change s.a ∈ Set.range (squareR d)
    rw [s.range]
    exact left_mem_Icc.mpr s.interval.le
  obtain ⟨v,hv'⟩ : ∃ v, squareR d v = s.b := by
    change s.b ∈ Set.range (squareR d)
    rw [s.range]
    exact right_mem_Icc.mpr s.interval.le
  have hn : p ≠ 0 := by
    rintro rfl
    exact hp (by simp [top,zeta,skew])
  have hg := s.slopeG_lt hv hG hk hθ hn
    (show squareR d u < squareR d v by rw [hu,hv']; exact s.interval)
  obtain ⟨t,-,ht⟩ := s.signal_arc hv hG hk hθ hr hp hu hv'
  refine ⟨![u,v,t],?_⟩
  rw [samples_det d θ γ p u v t (s.signal_turns hv hG hk hθ hr p hu hv')]
  exact mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    (sub_ne_zero.mpr ht))) (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hg.ne'))

include s

theorem end_rank {F₁} (hr : StrengthRate d F₁) {p : Plane}
    (hp : p ≠ 0) (he : p.2 = 0) :
    ∃ a : Fin 3 → ℝ, (samples d θ γ p a).det ≠ 0 :=
  s.samples_rank hv hG hk hθ hr (s.top_end hv hk hp he)

end Shell
end QS.FlatFixed
