module

public import QS.Proofs.TransverseCenterCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The integral-rate criterion at the five possible saddle points.
We use the scalar eliminations for `ParticularAlgebraicity` unchanged. Only the middle side
needs the linear pressure constraint. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {w : Chart A} {D : Derivation ℂ A A}
    {χ : A →ₐ[ℂ] ℂ} {r : ℂ}

structure Tangent (w : Chart A) (D : Derivation ℂ A A) (χ : A →ₐ[ℂ] ℂ) (r : ℂ) where
  L : A →ₗ[ℂ] ℂ
  ne : L ≠ 0
  bad : Fixed.Forbidden r
  prod : ∀ x y, L (x*y) = χ x*L y+χ y*L x
  diff : ∀ x, L (D x) = r*L x
  scalar : ∀ c, L (algebraMap ℂ A c) = 0

def Middle (w : Chart A) (D : Derivation ℂ A A) :=
  ∀ (χ : A →ₐ[ℂ] ℂ) (r : ℂ) (v : Tangent w D χ r), w.Side χ 2 →
    v.L w.x = 0 → v.L w.c = 0 → v.L w.l = 0 → v.L w.t = 0 →
    v.L w.a = 0 → v.L w.y = 0 → 44*v.L w.b+24*v.L w.s = 0

namespace Tangent

variable (v : Tangent w D χ r) (g : w.Site χ) (f : w.Rules D)

theorem one : v.L 1 = 0 := by simpa using v.scalar 1
theorem num (n : ℕ) [n.AtLeastTwo] : v.L (OfNat.ofNat n) = 0 := by
  simpa only [map_ofNat] using v.scalar (OfNat.ofNat n)

include g in
theorem kill (x : A) (he : r*v.L x = -(χ w.rate)*v.L x) : v.L x = 0 := by
  have hn : r+χ w.rate ≠ 0 := by
    rw [rate,map_sub,map_mul]
    rcases g with h|h|h|h|h
    · rw [h.a,h.b,h.t,mul_one,zero_sub,← sub_eq_add_neg]; exact v.bad.two
    · rw [h.a,h.b,zero_mul,sub_zero,add_zero]; exact v.bad.nonzero
    · rw [h.a,h.b,h.t,mul_one,sub_self,add_zero]; exact v.bad.nonzero
    · rw [h.a,h.b,h.t,mul_one,show (1:ℂ)-2 = -1 by norm_num,← sub_eq_add_neg]
      exact v.bad.one
    rw [h.a,h.b,h.t,mul_one,show (1:ℂ)-3 = -2 by norm_num,← sub_eq_add_neg]
    exact v.bad.two
  exact (mul_eq_zero.mp (show (r+χ w.rate)*v.L x = 0 by linear_combination he)).resolve_left hn

include g f in
theorem c : v.L w.c = 0 := by
  apply v.kill g
  rw [← v.diff,f.dc,v.prod,map_neg,g.c,zero_mul,add_zero]

include g f in
theorem l : v.L w.l = 0 := by
  have he := v.diff w.l
  rw [f.dl,v.prod,map_mul,map_sub,map_ofNat,map_one,g.x,g.l] at he
  exact (mul_eq_zero.mp (show (r+2)*v.L w.l = 0 by linear_combination -he)).resolve_left v.bad.neg

include g f in
theorem x : v.L w.x = 0 := by
  apply v.kill g
  obtain ⟨i,j,h⟩ := f.dx
  rw [← v.diff,sub_eq_iff_eq_add.mp h]
  simp only [map_add,v.prod,map_sub,g.c,g.x,g.l,v.c g f,v.l g f]
  ring

include g f in
theorem axis {z : A} (hz : w.AxisIdeal z) : v.L z = 0 := by
  obtain ⟨i,j,k,rfl⟩ := hz
  simp only [map_add,v.prod,g.x,g.c,g.l,v.x g f,v.c g f,v.l g f,mul_zero,zero_mul,add_zero]

include f in
theorem dt : r*v.L w.t = χ w.b*(2*χ w.t*v.L w.t) + (χ w.t^2-1)*v.L w.b := by
  rw [← v.diff,f.dt,v.prod,map_sub,map_sub,v.one,map_one,pow_two,v.prod,map_mul]
  ring

include g f in
theorem t (ht : χ w.t = 1) : v.L w.t = 0 := by
  have he := v.dt f
  rw [ht] at he
  have hn : r-2*χ w.b ≠ 0 := by
    rcases g with h|h|h|h|h
    · rw [h.b,show (2:ℂ)*2 = 4 by norm_num]; exact v.bad.four
    · rw [h.b,mul_zero,sub_zero]; exact v.bad.nonzero
    · rw [h.b,mul_one]; exact v.bad.two
    · rw [h.b,show (2:ℂ)*2 = 4 by norm_num]; exact v.bad.four
    rw [h.b,show (2:ℂ)*3 = 6 by norm_num]; exact v.bad.six
  exact (mul_eq_zero.mp (show (r-2*χ w.b)*v.L w.t = 0 by linear_combination he)).resolve_left hn

include f in
theorem db : r*v.L w.b = v.L w.s - (χ w.a-2*χ w.b*χ w.t)*v.L w.b -
    χ w.b*v.L w.a + (χ w.b)^2*v.L w.t := by
  rw [← v.diff,f.db,map_sub,v.prod,map_sub,map_mul,map_sub,v.prod]
  ring

include g f in
theorem dy : r*v.L w.y = 2*(1-χ w.a)*v.L w.y - 2*χ w.y*v.L w.a := by
  rw [← v.diff,f.dy,v.prod,v.prod,map_mul,map_sub,map_sub,map_sub,map_sub,
    map_ofNat,map_one,g.x,v.x g f,v.one,v.num]
  ring

include g f in
theorem impossible (ht : v.L w.t = 0) (ha : v.L w.a = 0) (hb : v.L w.b = 0)
    (hs : v.L w.s = 0) (hy : v.L w.y = 0) : False := by
  apply v.ne
  apply LinearMap.ext
  refine w.induction (fun z => v.L z = 0) ?_ ?_ v.scalar (v.x g f) ht ha hb hs hy
    (v.c g f) (v.l g f)
  · intro x y a b; rw [map_add,a,b,add_zero]
  intro x y a b; rw [v.prod,a,b,mul_zero,mul_zero,add_zero]

include g f in
theorem radial :
    r*(4*v.L w.a+v.L w.y) = (χ w.b*χ w.t-3*χ w.a+2)*(4*v.L w.a+v.L w.y) := by
  have he := v.axis g f f.core.1
  rw [v.prod,v.num,map_ofNat,mul_zero,add_zero,map_sub,v.diff,v.prod,g.err,zero_mul,add_zero] at he
  simp only [errA,speedA,map_add,map_sub,v.prod,map_mul,v.num,map_ofNat,mul_zero,add_zero] at he
  linear_combination he/2

def spinLinear (t b y T B S Y : ℂ) :=
  16*S+(32-4*y)*B+((2*y+16)*t-4*b)*Y+(y^2+16*y)*T

include g f in
theorem spin :
    r*spinLinear (χ w.t) (χ w.b) (χ w.y) (v.L w.t) (v.L w.b) (v.L w.s) (v.L w.y) =
      χ w.speedS * spinLinear (χ w.t) (χ w.b) (χ w.y) (v.L w.t) (v.L w.b) (v.L w.s) (v.L w.y)
      + χ w.errS*(2*(χ w.t*v.L w.b+χ w.b*v.L w.t)+v.L w.y)
      + χ w.link*(4*v.L w.a+v.L w.y) := by
  have he := v.axis g f f.core.2
  rw [v.prod,v.num,map_ofNat,mul_zero,add_zero,map_sub,v.diff,map_add,v.prod,v.prod,
    g.err,zero_mul,add_zero] at he
  have hs : v.L w.errS =
      spinLinear (χ w.t) (χ w.b) (χ w.y) (v.L w.t) (v.L w.b) (v.L w.s) (v.L w.y) := by
    simp only [errS,spinLinear,pow_two,map_add,map_sub,v.prod,map_mul,v.num,map_ofNat]
    ring
  rw [hs] at he
  have ha : v.L w.errA = 4*v.L w.a+v.L w.y := by
    rw [errA,map_add,v.prod,map_ofNat,v.num,mul_zero,add_zero]
  have hv : v.L w.speedS = 2*(χ w.t*v.L w.b+χ w.b*v.L w.t)+v.L w.y := by
    rw [speedS,map_add,v.prod,v.prod,v.num,map_mul,map_ofNat]
    ring
  rw [ha,hv] at he
  linear_combination he/6

include v g f in
theorem eliminate (m : w.Middle D) : False := by
  have hy := v.dy g f
  have hb := v.db f
  have ha := v.radial g f
  have hs := v.spin g f
  simp only [speedS,errS,spinLinear,link,map_neg,map_mul,map_add,map_sub,map_pow,map_ofNat] at hs
  have kill := v.impossible g f
  have ht := v.t g f
  rcases g with h|h|h|h|h
  · have t := ht h.t
    simp only [h.a,h.b,h.s,h.t,h.y,t] at ha hb hs hy
    obtain ⟨a,b,s,y⟩ := v.bad.star (a := v.L w.a) (b := v.L w.b) (s := v.L w.s) (y := v.L w.y)
      (by linear_combination hy) (by linear_combination (ha-hy)/4)
      (by linear_combination hb) (by linear_combination (hs-32*hb-8*hy)/16)
    exact kill t a b s y
  · have tt := v.dt f
    simp only [h.a,h.b,h.s,h.y,h.t] at ha hb hs hy tt
    obtain ⟨t,a,b,s,y⟩ := v.bad.rim (t := v.L w.t) (a := v.L w.a) (b := v.L w.b)
      (s := v.L w.s) (y := v.L w.y) (χ w.t)
      (by linear_combination tt) (by linear_combination hy) (by linear_combination (ha-hy)/4)
      (by linear_combination hb) (by linear_combination (hs-32*hb-16*χ w.t*hy)/16)
    exact kill t a b s y
  · have t := ht h.t
    simp only [h.a,h.b,h.s,h.t,h.y,t] at ha hb hs hy
    obtain ⟨a,b,s,y⟩ := v.bad.side₁ (a := v.L w.a) (b := v.L w.b) (s := v.L w.s) (y := v.L w.y)
      (by linear_combination hy) (by linear_combination (ha-hy)/4)
      (by linear_combination hb) (by linear_combination (hs-48*hb-4*hy)/16)
    exact kill t a b s y
  · have t := ht h.t
    simp only [h.a,h.b,h.s,h.t,h.y,t] at ha hb hs hy
    have e : w.Site χ := .inr (.inr (.inr (.inl h)))
    obtain ⟨a,b,s,y⟩ := v.bad.side₂ (a := v.L w.a) (b := v.L w.b) (s := v.L w.s) (y := v.L w.y)
      (by linear_combination hy) (by linear_combination (ha-hy)/4)
      (by linear_combination hb) (by linear_combination (hs-48*hb)/16)
      (m χ r v h (v.x e f) (v.c e f) (v.l e f) t)
    exact kill t a b s y
  have t := ht h.t
  simp only [h.a,h.b,h.s,h.t,h.y,t] at ha hb hs hy
  obtain ⟨a,b,s,y⟩ := v.bad.side₃ (a := v.L w.a) (b := v.L w.b) (s := v.L w.s) (y := v.L w.y)
    (by linear_combination hy) (by linear_combination (ha-hy)/4)
    (by linear_combination hb) (by linear_combination (hs-48*hb+4*hy)/16)
  exact kill t a b s y

end Tangent

theorem Site.rates [IsDomain A] [Algebra.FiniteType ℂ A]
    (g : w.Site χ) (f : w.Rules D) (dim : Two A) (m : w.Middle D) :
    (g.fixed f dim).IntegralRates := by
  apply Fixed.rates_of_vectors χ rfl
  intro r h v
  let t : Tangent w D χ r := ⟨v.L,v.ne,h,v.prod h rfl,v.eigen,v.constant h⟩
  exact t.eliminate g f m

end
end QS.RankTransverse.V.Fast.Angle.Chart
