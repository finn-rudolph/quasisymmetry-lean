module

public import QS.Proofs.ZeroJoinHighBlock
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The order-zero and order-one projections of the slow minor.
When F is constant on the joining meridian all shifted entries vanish
there. Differentiating the minor twice then gives the minor of first
derivatives. -/

@[expose] public section
namespace QS.Meridian.High

section
variable {R K : Type} [CommRing R] [Field K] [CharZero K]

theorem second_product (p : R →+* K) (X : R →+ R)
    (hd : ∀ a b, X (a*b) = X a*b+a*X b)
    {a b c d} (ha : p a = 0) (hb : p b = 0) (hc : p c = 0) (he : p d = 0)
    (h : a*d-b*c = 0) : p (X a)*p (X d) - p (X b)*p (X c) = 0 := by
  have hh := congrArg p (congrArg X (congrArg X h))
  simp only [map_sub X,map_add X,hd,map_zero X,p.map_sub,p.map_add,p.map_mul,p.map_zero,
    ha,hb,hc,he] at hh
  apply mul_left_cancel₀ (show (2:K) ≠ 0 by norm_num)
  linear_combination hh

end

namespace Point.View

noncomputable section

variable {b : Point 0} {K : Type} [Field K] (v : b.View K)

def F := v.p b.data.H / v.p b.data.J
def F₁ (c : ℝ) := v.X (b.data.H - b.const c*b.data.J) / v.p b.data.J
def M (c : ℝ) := (v.num c)^2*(v.X b.data.A)^2

def basic : Layer b.Q K where
  g := b.slow
  J := b.data.J
  H := b.data.H
  c := 0
  T := b.T
  p := v.p
  D := v.dot
  Z := ⊤
  Y := v.p.toAddMonoidHom
  F := v.F
  L := 0
  prod := v.dprod
  shift := by intro x; rw [zero_mul,map_zero,zero_mul]
  smooth := fun _ _ => trivial
  coeff := fun a c _ => v.p.map_mul a c
  minor := by
    intro a _ d _ e _ f _ h
    have he := congrArg v.p h
    rw [v.p.map_sub,v.p.map_mul,v.p.map_mul,v.p.map_zero] at he
    exact he
  dp := v.dp
  dy := fun x _ => v.dp x
  pa := v.a₀
  pb := v.b₀
  pt := v.t₀
  pm := v.m₀
  zH := trivial
  yH := by
    change v.p _ = _
    rw [zero_mul,sub_zero,F,div_mul_cancel₀ _ v.J_ne]
  zw := trivial
  yw := by rw [zero_mul,map_zero]
  zr := trivial
  yr := by rw [zero_mul,zero_mul,neg_zero,map_zero]

theorem transverse_w (c : ℝ) (h : v.F = v.num c) :
    v.X (b.const c*(b.slow.t-b.slow.a-b.const c*b.slow.b)) = v.p b.slow.i * v.M c := by
  have H := v.relation
  change _ + v.F*_ = 0 at H
  rw [h] at H
  have he : v.X (b.const c) = 0 := by rw [X,b.Xc,v.p.map_zero]
  have hs (x y) : v.X (x-y) = v.X x-v.X y := by rw [X,map_sub b.X,v.p.map_sub]
  rw [v.xp,hs,hs,v.xp,he,zero_mul,zero_mul,zero_add,zero_add]
  rw [v.m₁] at H
  unfold M num
  unfold num at H
  linear_combination -(v.p (b.const c))*H

theorem transverse_r (c : ℝ) :
    v.X (-(b.const c*b.const c*b.slow.m)) = v.p b.slow.i * v.M c := by
  have hn (y) : v.X (-y) = -v.X y := by rw [X,map_neg b.X,v.p.map_neg]
  rw [hn,v.xp,v.m₀,mul_zero,zero_add,v.m₁,v.p.map_mul,M,num]
  ring

def normal [CharZero K] (c : ℝ) (h : v.F = v.num c) : Layer b.Q K where
  g := b.slow
  J := b.data.J
  H := b.data.H
  c := b.const c
  T := b.T
  p := v.p
  D := v.dot
  Z := RingHom.ker v.p
  Y := v.p.toAddMonoidHom.comp b.X
  F := v.F₁ c
  L := v.p b.slow.i * v.M c
  prod := v.dprod
  shift := by intro x; rw [b.prodT,b.Tc,zero_mul,zero_add]
  smooth := fun _ hx => v.deriv_of_zero hx
  coeff := by
    intro a d hd
    change v.p d = 0 at hd
    change v.X _ = _ * v.X _
    rw [v.xp,hd,mul_zero,zero_add]
  minor := fun _ ha _ hd _ he _ hf => second_product v.p b.X b.prodX ha hd he hf
  dp := v.dp
  dy := fun x hx => v.dx x hx
  pa := v.a₀
  pb := v.b₀
  pt := v.t₀
  pm := v.m₀
  zH := by
    rw [RingHom.mem_ker,v.p.map_sub,v.p.map_mul,sub_eq_zero]
    exact (div_eq_iff v.J_ne).mp h
  yH := (div_mul_cancel₀ _ v.J_ne).symm
  zw := by
    rw [RingHom.mem_ker,v.p.map_mul,v.p.map_sub,v.p.map_sub,v.p.map_mul,v.t₀,v.a₀,v.b₀,
      sub_zero,mul_zero,sub_zero,mul_zero]
  yw := v.transverse_w c h
  zr := by
    rw [RingHom.mem_ker,v.p.map_neg,v.p.map_mul,v.m₀,mul_zero,neg_zero]
  yr := v.transverse_r c

end
end Point.View
end QS.Meridian.High
