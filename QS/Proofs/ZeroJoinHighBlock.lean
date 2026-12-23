module

public import QS.Proofs.ZeroJoinHighTrack
public import QS.Proofs.ZeroJoinHighLayer
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The smooth slow block identity `J(a − t) + H(b − m) = 0` and its specialization at the
joining leaf. The order-one leak is entirely from the magnetic pitch. -/

@[expose] public section
namespace QS.Meridian.High

theorem Data.block_relation {R : Type} [CommRing R] (g : Data R) (T : R → R)
    (h : g.c*g.ci = 1) :
    g.J*((g.block T).a-(g.block T).t) + g.H*((g.block T).b-(g.block T).m) = 0 := by
  simp only [block,dd,du,Δ,γ,J]
  linear_combination (g.C T * g.β * g.f * g.A^2 * g.H^2)*h

namespace Point
noncomputable section

abbrev slow (b : Point 0) := b.data.block b.T

namespace View

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

theorem beta : v.p b.data.β = v.p b.k := by
  rw [b.beta_eq,v.p.map_sub,v.p.map_mul,v.eta,zero_mul,sub_zero]
theorem J : v.p b.data.J = v.p b.k := by
  rw [b.cyclic.J,v.p.map_mul,v.p.map_add,v.p.map_one,v.eta,v.beta,add_zero,mul_one]
theorem H : v.p b.data.H = v.p b.r*v.p b.g := by
  rw [b.H_eq,v.p.map_mul,v.p.map_sub,v.p.map_mul,v.eta,zero_mul,sub_zero]
theorem i_ne : v.p b.slow.i ≠ 0 := v.i_ne_of_gamma b.join.gamma_zero

theorem m : v.p b.data.m = v.X b.data.A*v.I := by
  rw [b.m_eq,b.pitch_eq,b.prodX,v.p.map_sub,v.p.map_add]
  simp only [v.p.map_mul,v.A,zero_mul,mul_zero,add_zero,sub_zero]

theorem pu : v.p b.data.pu = 0 := by
  simp only [b.pu_eq,v.p.map_mul,v.eta,mul_zero,zero_mul]
theorem a₀ : v.p b.slow.a = 0 := by
  simp only [slow,Data.block,Data.dd,Data.du,v.p.map_add,v.p.map_mul,v.pu,v.A,
    zero_mul,mul_zero,zero_add]
theorem b₀ : v.p b.slow.b = 0 := by
  rw [slow,Data.block,v.p.map_mul,v.A,zero_mul]
theorem t₀ : v.p b.slow.t = 0 := by
  rw [slow,Data.block,v.p.map_mul,v.pu,zero_mul]
theorem m₀ : v.p b.slow.m = 0 := by
  rw [slow,Data.block,v.p.map_mul,v.p.map_mul,v.p.map_neg,v.A,neg_zero,zero_mul,zero_mul]
theorem m₁ : v.X b.slow.m = -(v.p b.slow.i*(v.X b.data.A)^2) := by
  simp only [slow,Data.block,X,b.prodX,map_neg,v.p.map_neg,v.p.map_mul,v.p.map_add,
    v.A,v.m]
  unfold I
  ring

theorem dx (x) (hx : v.p x = 0) : v.X (b.slow.d*b.T x) = v.p b.slow.i*v.dot (v.X x) := by
  rw [v.xp,v.xt,← v.map,hx,map_zero,mul_zero,mul_zero,zero_add,add_zero,v.scale_d]

theorem relation : v.X b.slow.a - v.X b.slow.t +
    (v.p b.data.H/v.p b.data.J)*(v.X b.slow.b - v.X b.slow.m) = 0 := by
  have h : b.data.J*(b.slow.a-b.slow.t)+b.data.H*(b.slow.b-b.slow.m) = 0 :=
    b.data.block_relation b.T b.c_inv
  have he := congrArg v.X h
  simp only [X,map_add b.X,map_sub b.X,b.prodX,v.p.map_add,v.p.map_mul,v.p.map_sub,v.a₀,v.t₀,
    v.b₀,v.m₀,map_zero b.X,v.p.map_zero,mul_zero,sub_zero,zero_add] at he
  apply mul_left_cancel₀ v.J_ne
  rw [mul_add,← mul_assoc (v.p b.data.J) (_ / _),mul_div_cancel₀ _ v.J_ne,mul_zero]
  exact he

end View
end
end Point
end QS.Meridian.High
