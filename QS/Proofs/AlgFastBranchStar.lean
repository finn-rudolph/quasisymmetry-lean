module

public import QS.Proofs.AlgFastBranchStarTests
import Mathlib.Tactic.Ring

/-! Follow the branch at the star. A moving angular branch with
nonzero Y goes directly to the fast chart. The other survivors
supply the next equilibrium. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.Path

open Pressure

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} {χ : u.horizon →ₐ[ℂ] ℂ} {f : u.Regular}
  {K : Type} [Field K] [Algebra ℂ K]

theorem first (p : Path f χ (residual d s) K) (g : u.Star χ) :
    u.Landing f.δ p.P ∨ ∃ ψ, u.Secondary ψ := by
  rcases p.slots.choose (p.mixed_products g) (p.axis_products g) with
    ⟨hx,hy,ha,hv,hb⟩|⟨hx,hy,ha,hv,he⟩|⟨θ,hx,hy,ha,hv,hc,hb⟩|
    ⟨hx,hy,hb,ha,hv⟩|⟨hx,hy,hb,hv,ha⟩|⟨hx,hy,hb,hv,ha⟩
  · exact ((p.tilt_match g hy ha hv hb).exclude p.curve
      (p.moving (by decide : 0 < 2) hx)).elim
  · exact .inl (p.landing (p.angular_match g hx ha he)
      (p.nonzero (n := 2) hy) (by decide : 0 < 4) hv)
  · obtain ⟨x,t,a,b,s⟩ := p.line_match g hx ha hv θ hc hb
    have l : u.Line p.P θ := ⟨hc,x,t,a,b,s,p.shifted (by decide : 0 < 2) hy⟩
    exact .inr (l.specialize p.curve)
  · have he := p.angular_match g hx (by rw [ha,hy]; ring) (by
      rw [Slots.discr,hy,add_zero,← pow_two]; exact hv)
    by_cases hY : u.y₀ ∈ p.P
    · exact .inr ((p.circle he hY hb).specialize p.curve)
    have ht : p.slots.v ≠ 0 := by
      intro h₀
      rw [h₀,mul_zero,zero_sub,neg_eq_zero] at hv
      exact hb (eq_zero_of_pow_eq_zero hv)
    exact .inl (p.landing he hY (by decide : 0 < 4) ht)
  · exact ((p.extra_match g hx hy hb ha).exclude p.curve
      (p.moving (by decide : 0 < 4) hv)).elim
  obtain ⟨z,n,hn,hz⟩ := p.moves
  exact (hz (p.constant_match g hx hy hb hv ha z n hn)).elim

end

end QS.ParticularAlg.Fast.Branch.Signed.Path
