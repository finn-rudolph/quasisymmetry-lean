module

public import QS.Proofs.MixedArcMomentum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The kinetic part at second order and the pure rotation jets. -/

@[expose] public section

namespace QS.MixedArc.Scale

variable {K : Type*} [Field K] [Algebra ℝ K] {s : Scale K} {a b c d : K} {n m i j : ℤ}

theorem Growth.freeze (ha : s.Growth n i a) (hd : s.Thin (n+1) (i+1) (s.v.D a))
    (hb : s.Growth m j b) : s.Lead (n+m+1) (i+j+1) (s.v.D (a*b)) (a*s.v.D b) := by
  refine ⟨by rw [add_assoc,add_assoc i]; exact ha.mul hb.deriv,?_⟩
  rw [s.v.hd.mul,add_sub_cancel_right,add_right_comm n m,add_right_comm i j]
  exact hd.mul hb

theorem Growth.freeze₂ (ha : s.Growth n i a) (hd : s.Thin (n+1) (i+1) (s.v.D a))
    (hb : s.Growth m j b) :
    s.Lead (n+m+1+1) (i+j+1+1) (s.v.D (s.v.D (a*b))) (a*s.v.D (s.v.D b)) := by
  apply (ha.freeze hd hb).deriv.trans
  rw [add_assoc n m,add_assoc i j]
  exact ha.freeze hd hb.deriv

theorem ratio [CharZero K] (s : Scale K) (p q : ℕ) [p.AtLeastTwo] [q.AtLeastTwo] :
    s.Growth 0 0 ((OfNat.ofNat p : K)/OfNat.ofNat q) := by
  have h := s.real ((OfNat.ofNat p : ℝ)/OfNat.ofNat q)
  rwa [map_div₀,map_ofNat,map_ofNat] at h

end QS.MixedArc.Scale

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Orbit

variable {s : Scale K} {c : Profile} {w iw m f x y T J : K} (p : Orbit s c w iw m f x y T J)

include p

variable (hp : 0 < s.δ)
include hp

theorem rotX₂ : s.Lead 3 2 (s.v.D (s.v.D x)) (-(T^2*x)) := by
  apply (p.dx hp).deriv.trans
  rw [s.v.hd.neg]
  exact (((p.H.freeze (p.t_flat hp) p.Y).trans (p.H.lead.mul (p.dy hp))).neg).congr (by ring)

theorem rotY₂ : s.Lead 3 2 (s.v.D (s.v.D y)) (-(T^2*y)) := by
  apply (p.dy hp).deriv.trans
  exact ((p.H.freeze (p.t_flat hp) p.X).trans (p.H.lead.mul (p.dx hp))).congr (by ring)

theorem flat₂ : s.Thin 3 3 (s.v.D (T^2)) := by
  rw [s.v.hd.sq]
  convert ((p.t_flat hp).mul p.H).mul (s.num 2) using 1 <;> ring

theorem rotX₃ : s.Lead 4 3 (s.v.D^[3] x) (T^3*y) := by
  apply (p.rotX₂ hp).deriv.trans
  rw [s.v.hd.neg]
  exact (((p.H.pow 2).freeze (p.flat₂ hp) p.X).trans
    ((p.H.pow 2).lead.mul (p.dx hp))).neg.congr (by ring)

theorem rotY₃ : s.Lead 4 3 (s.v.D^[3] y) (-(T^3*x)) := by
  apply (p.rotY₂ hp).deriv.trans
  rw [s.v.hd.neg]
  exact (((p.H.pow 2).freeze (p.flat₂ hp) p.Y).trans
    ((p.H.pow 2).lead.mul (p.dy hp))).neg.congr (by ring)

theorem rotX₄ : s.Lead 5 4 (s.v.D^[4] x) (T^4*x) := by
  apply (p.rotX₂ hp).deriv.deriv.trans
  rw [s.v.hd.neg,s.v.hd.neg]
  exact (((p.H.pow 2).freeze₂ (p.flat₂ hp) p.X).trans
    ((p.H.pow 2).lead.mul (p.rotX₂ hp))).neg.congr (by ring)

theorem rotY₄ : s.Lead 5 4 (s.v.D^[4] y) (T^4*y) := by
  apply (p.rotY₂ hp).deriv.deriv.trans
  rw [s.v.hd.neg,s.v.hd.neg]
  exact (((p.H.pow 2).freeze₂ (p.flat₂ hp) p.Y).trans
    ((p.H.pow 2).lead.mul (p.rotY₂ hp))).neg.congr (by ring)

theorem flatW : s.Thin 3 1 (s.v.D w) := p.dW.drop hp 3 1 (by decide) (by decide) (by decide)

theorem norm₂ : s.Lead 5 2 (s.v.D (s.v.D (w*(x+algebraMap ℝ K c.e*m)))) (w*(-(T^2*x))) := by
  apply (p.W.freeze₂ (p.flatW hp) (p.X.add ((s.real c.e).mul p.M))).trans
  rw [s.v.hd.add,s.v.hd.add,s.v.hd.const_mul,s.v.hd.const_mul]
  have h := ((s.real c.e).mul p.dM.deriv).drop hp 3 2 (by decide) (by decide) (by decide)
  exact (p.W.lead.mul ((p.rotX₂ hp).add h.lead)).congr (by ring)

theorem norm₄ : s.Lead 7 4 (s.v.D^[4] (w*(x+algebraMap ℝ K c.e*m))) (w*(T^4*x)) := by
  apply (p.norm₂ hp).deriv.deriv.trans
  apply (p.W.freeze₂ (p.flatW hp) (p.rotX₂ hp).main).trans
  rw [s.v.hd.neg,s.v.hd.neg]
  exact p.W.lead.mul ((((p.H.pow 2).freeze₂ (p.flat₂ hp) p.X).trans
    ((p.H.pow 2).lead.mul (p.rotX₂ hp))).neg.congr (by ring))

theorem h31_top :
    s.Lead 3 2 (h31 iw (fun i => s.v.D^[i] x) (fun i => s.v.D^[i] y))
      ((8/3)*T^2*x + 16*iw*x*(x^2+y^2)*T^2) := by
  have h1 := (s.ratio 8 3).neg.lead.mul (p.rotX₂ hp)
  have h2 := ((((s.num 48).mul p.V).lead.mul (p.rotX₂ hp)).mul (p.Y.pow 2).lead)
  have h4 := (((s.num 64).mul p.V).mul p.X).lead.mul ((p.dy hp).pow 2)
  have h5 := ((((s.num 96).mul p.V).mul p.X).mul p.Y).lead.mul (p.rotY₂ hp)
  have h6 := (((s.num 64).mul p.V).mul p.X).lead.mul ((p.dx hp).pow 2)
  have h7 := (((s.num 48).mul p.V).mul (p.X.pow 2)).lead.mul (p.rotX₂ hp)
  exact (((((h1.sub h2).add h4).add h5).add h6).add h7).congr (by ring)

end Orbit

end
end QS.RankMixed.MixedArc
