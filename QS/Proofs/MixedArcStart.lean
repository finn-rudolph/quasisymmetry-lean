module

public import QS.Proofs.MixedArcRoots
public import QS.Data.MixedArcAngularJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Pass from the angular chart to its leading equations and to the rates of the coefficients. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Angular

variable {p : Germ K} {r θ : ℚ} {L l N g i a t Y u b : K} {c : Profile}

namespace Point

variable (h : Point p θ c L l N g i a t Y u b)

include h

theorem leadL : p.Van (p.D L-L*(2+L/2)) := by
  rw [h.dL]
  convert h.tsmall.prod (((h.hL.power 2).prod (p.real c.e)).prod (regular_frac p 2)) using 1
  ring

theorem mass_reg : p.Reg (mass i l g a t Y) :=
  (h.ha.term.prod h.tsmall.term).add
    (((((p.num 2).prod h.hi).prod h.yreg).prod h.hl).prod h.hg.term)

theorem leadN : p.Van (p.D N- -L*N/2) := by
  rw [h.dN]
  have h1 := h.tsmall.prod (((h.hL.prod h.hN).prod (p.real c.e)).prod (regular_frac p 2))
  have h2 := h.ha.prod (((p.num 2).prod h.hN).prod h.mass_reg)
  convert (h1.add h2).neg using 1
  ring

theorem leading : Face.Equations p L u b := by
  have ht : p.Range t θ θ := ⟨⟨h.mt,h.ht.bound⟩,h.pos,by linarith [h.pos]⟩
  have hu := ht.const h.hu
  have hb := ht.const h.hb
  refine ⟨h.coeff,h.hu,h.hb,h.leadL,?_,?_,?_⟩
  · convert (h.turn_jet hu hb).first using 1
    unfold turn0
    ring
  · convert (h.torque_jet hu hb).first using 1
    unfold torque0
    ring
  · convert (h.row_jet hu hb).first.neg using 1
    unfold face row0
    ring

theorem lead_time {u0 u1 u2 b0 b1 b2 z j : K}
    (hu : p.Taylor t θ r u u0 u1 u2 0 z) (hb : p.Taylor t θ r b b0 b1 b2 0 j)
    (n : ℕ) (hr : r ≤ n*θ) :
    p.Err r (p.D (t^n)-n*(2-u0)*t^n) := by
  have h1 := (h.rho_jet hu hb).first
  have h2 := h.ha.prod (((h.hg.term.prod h.hi).prod h.hl).prod (p.num 2))
  have hn : p.Reg (n : K) := by simpa only [map_natCast] using p.real (n:ℝ)
  have hv := hu.scale.top hr ((h1.add h2).smul hn)
  rcases n with _|n
  · simp only [pow_zero,Nat.cast_zero,zero_mul,sub_zero,p.hd.one]
    exact p.zero r
  · rw [p.hd.pow,h.dt]
    convert hv using 1
    unfold rho0
    push_cast
    ring

end Point

end Angular

end
end QS.RankMixed.MixedArc
