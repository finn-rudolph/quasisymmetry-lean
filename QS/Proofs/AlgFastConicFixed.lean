module

public import QS.Lib.IndependentClockDimensionCurves
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Stationarity with arbitrary Euler multiplier. Keep the
homogeneous equation in all six coordinates until a case has
eliminated the redundant variables. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open IndependentClock IndependentClock.Shell IndependentClock.Pole.Formula

section
variable {K : Type*} [CommRing K]

def quart (x u v a b s : K) :=
  -45*x^3*(u+a) +
  x^2*(32*u^2-98*u*a-42*v^2-26*v*b+20*a^2-14*b^2) +
  x*(40*u^3+72*u^2*a-40*u*v^2-156*u*v*b-80*u*a^2-20*u*b^2-52*v^2*a+
    12*v*a*b-24*v*s-32*a^3-32*a*b^2-8*b*s) +
  (-64*u^4+176*u^3*a+64*u^2*v^2-144*u^2*v*b-16*u^2*b^2-112*u*v^2*a-
    208*u*v*a*b-128*u*v*s-8*u*a^3+8*u*a*b^2-8*u*b*s+16*v^3*b+
    128*v^2*a^2+32*v^2*b^2+88*v*a^2*b+56*v*a*s+8*v*b^3+32*a^4+8*s^2)

def spin (x u v a b s m : K) :=
  -8*a*s-5*x^2*v-5*x^2*b-9*x*u*b-13*x*v*a-12*x*a*b-5*x*s-20*u*a*b-
    4*u*s+4*v*b^2+4*m*s

end

variable {K : Type*} [Field K]

theorem quart_value (y : ℕ → K) :
    value y quartic = quart (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) := by
  norm_num [quartic,cubic,quadratic,mixed,Shell.base,p,x,t,a,b,s,add,mul,value,quart]
  ring

structure Fixed (x u v a b s m : K) : Prop where
  dx : x^2+m*x = 0
  dp : a*u-b*v+m*u = 0
  dt : a*v+b*u+m*v = 0
  da : -4*a^2+(x*(u+a)+4*u*a)+2*m*a = 0
  db : s+m*b = 0
  ds : spin x u v a b s m = 0
  q : quart x u v a b s = 0

def Still (y : ℕ → K) (m : K) :=
  Fixed (y 4) (y 5) (y 12) (y 40) (y 41) (y 42) m

theorem still {δ : Derivation ℤ K K} {y : ℕ → K} {m : K} (h : System δ y m)
    (hz : ∀ i ∈ Slice.coords, δ (y i) = 0) : Still y m := by
  refine ⟨h.dx.symm.trans (hz _ (by decide)),h.dp.symm.trans (hz _ (by decide)),
    h.dt.symm.trans (hz _ (by decide)),?_,h.db.symm.trans (hz _ (by decide)),?_,
    (quart_value _).symm.trans h.row⟩
  · have hh := h.da.symm
    rw [hz 40 (by decide),mul_zero] at hh
    norm_num [radial,x,p,a,add,mul,value] at hh
    linear_combination hh
  have hh := h.ds.symm
  rw [hz 42 (by decide),mul_zero] at hh
  norm_num [angular,x,p,t,a,b,s,add,mul,value] at hh
  unfold spin
  linear_combination hh

end

/-! Elementary stationary cases. For p nonzero and beta zero,
the radial equation leaves three possible pairs of normalized tilt
and radial speed. The quartic fixes the remaining square in each. -/

noncomputable section

open IndependentClock

variable {K : Type*} [Field K] [CharZero K] {x u v a b s m : K}

def Shapes (x u v a b s : K) :=
  (x = 0 ∧ u = 0 ∧ v = 0 ∧ s^2+4*a^4 = 0) ∨
  (∃ j, j^2+1 = 0 ∧ v+j*u = 0 ∧ b-j*(a+2*u) = 0 ∧ (x+4*u)*a+x*u = 0 ∧
    2*s-j*(x*u+x*a+4*u*a-4*a^2-8*u^2) = 0) ∨
  (b = 0 ∧ s = 0 ∧
    ((x = 0 ∧ u = 0 ∧ a = 0) ∨
     (v = 0 ∧ u = 0 ∧ a = 0) ∨
     (u ≠ 0 ∧ ((x = 0 ∧ a = 0 ∧ v^2 = u^2) ∨
      (x = 0 ∧ 3*a = 2*u ∧ 117*v^2+145*u^2 = 0) ∨
      (x = u ∧ a = u ∧ v = 0)))))

namespace Fixed

private theorem tilt (h : Fixed x 0 0 a b s m) (hx : x ≠ 0) : a = 0 ∧ b = 0 ∧ s = 0 := by
  have hm : m = -x := by
    apply add_eq_zero_iff_eq_neg.mp
    apply (mul_eq_zero.mp (show (m+x)*x = 0 by linear_combination h.dx)).resolve_right hx
  subst m
  have hs : s = x*b := by linear_combination h.db
  subst s
  have ha : a*(4*a+x) = 0 := by linear_combination -h.da
  have hd := h.ds
  unfold spin at hd
  have hi : x*b*(20*a+14*x) = 0 := by linear_combination -hd
  have hb : b = 0 := by
    by_contra hb
    have hh := (mul_eq_zero.mp hi).resolve_left (mul_ne_zero hx hb)
    apply hx
    rcases mul_eq_zero.mp ha with ha|ha
    · linear_combination hh/14-10*ha/7
    · linear_combination hh/9-5*ha/9
  subst b
  refine ⟨?_,rfl,mul_zero _⟩
  rcases mul_eq_zero.mp ha with ha|ha
  · exact ha
  have he : a = -x/4 := by linear_combination ha/4
  subst a
  have hq := h.q
  unfold quart at hq
  exact (pow_ne_zero 4 hx (by linear_combination 8*hq/105)).elim

theorem absent (h : Fixed x 0 v a b s m) : Shapes x 0 v a b s := by
  by_cases hv : v = 0
  · subst v
    by_cases hx : x = 0
    · subst x
      refine .inl ⟨rfl,rfl,rfl,?_⟩
      have hh := h.q
      unfold quart at hh
      linear_combination hh/8
    obtain ⟨ha,hb,hs⟩ := h.tilt hx
    exact .inr (.inr ⟨hb,hs,.inr (.inl ⟨rfl,rfl,ha⟩)⟩)
  have hb := (mul_eq_zero.mp (show b*v = 0 by linear_combination -h.dp)).resolve_right hv
  subst b
  have hs : s = 0 := by linear_combination h.db
  have hm : m = -a := add_eq_zero_iff_eq_neg.mp
    ((mul_eq_zero.mp (show (m+a)*v = 0 by linear_combination h.dt)).resolve_right hv)
  subst m
  have hx : x*(x-a) = 0 := by linear_combination h.dx
  have ha : a = 0 := by
    apply eq_zero_of_pow_eq_zero (n := 2)
    rcases mul_eq_zero.mp hx with hx|hx
    · linear_combination (a*hx-h.da)/6
    · linear_combination (a*hx-h.da)/5
  subst a
  have he : x = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination hx)
  exact .inr (.inr ⟨rfl,hs,.inl ⟨he,rfl,rfl⟩⟩)

theorem constant (h : Fixed x u v a 0 s m) (hu : u ≠ 0) : Shapes x u v a 0 s := by
  have hs : s = 0 := by linear_combination h.db
  subst s
  have hm : m = -a := add_eq_zero_iff_eq_neg.mp
    ((mul_eq_zero.mp (show (m+a)*u = 0 by linear_combination h.dp)).resolve_right hu)
  subst m
  refine .inr (.inr ⟨rfl,rfl,.inr (.inr ⟨hu,?_⟩)⟩)
  have hq := h.q
  unfold quart at hq
  by_cases ha : a = 0
  · subst a
    have hx : x = 0 := eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h.dx)
    subst x
    exact .inl ⟨rfl,rfl,sub_eq_zero.mp ((mul_eq_zero.mp
      (show u^2*(v^2-u^2) = 0 by linear_combination hq/64)).resolve_left (pow_ne_zero _ hu))⟩
  right
  rcases mul_eq_zero.mp (show x*(x-a) = 0 by linear_combination h.dx) with hx|hx
  · subst x
    have he := (mul_eq_zero.mp (show a*(3*a-2*u) = 0 by linear_combination -h.da/2)).resolve_left ha
    refine .inl ⟨rfl,sub_eq_zero.mp he,?_⟩
    rw [show a = 2*u/3 by linear_combination he/3] at hq
    apply (mul_eq_zero.mp (show u^2*(117*v^2+145*u^2) = 0 by
      linear_combination 81*hq/32)).resolve_left (pow_ne_zero _ hu)
  have he := sub_eq_zero.mp hx
  subst x
  have he := sub_eq_zero.mp ((mul_eq_zero.mp
    (show a*(a-u) = 0 by linear_combination -h.da/5)).resolve_left ha)
  subst a
  refine .inr ⟨rfl,rfl,?_⟩
  exact eq_zero_of_pow_eq_zero (n := 2) ((mul_eq_zero.mp
    (show u^2*v^2 = 0 by linear_combination -hq/54)).resolve_left (pow_ne_zero _ hu))

end Fixed
end

/-! The stationary case with nonzero angular speed. The two planar
equations give an isotropic pair. At x = 0 the radial equation factors
through a. At x = -m it factors as (4a-m)(u-a). Only a few univariate
quartic evaluations are then needed. -/

noncomputable section

open IndependentClock

namespace Fixed

variable {K : Type*} [Field K] [CharZero K] {x u v a b s m j : K}

private def atJ (x u a m j : K) :=
  Fixed x u (-j*u) a (j*(a+m)) (-m*(j*(a+m))) m

omit [CharZero K] in
private theorem angular_eq (h : atJ x u a m j) (hj : j^2 = -1) :
    (4*(2*a-m)*(m-2*u)-5*x^2-9*x*u-12*x*a+5*x*m)*(a+m)+5*x^2*u+13*x*u*a = 0 := by
  have hn : j ≠ 0 := fun he => by simp [he] at hj
  apply (mul_eq_zero.mp (show j*((4*(2*a-m)*(m-2*u)-5*x^2-9*x*u-12*x*a+5*x*m)*(a+m)+
    5*x^2*u+13*x*u*a) = 0 from ?_)).resolve_left hn
  have hh := h.ds
  unfold spin at hh
  linear_combination hh+4*j*u*(a+m)^2*hj

private theorem centred (h : atJ 0 u a m j) (hu : u ≠ 0)
    (hk : a+m ≠ 0) (hj : j^2 = -1) : a = 0 ∧ m = 2*u := by
  have hd := angular_eq h hj
  have hf := (mul_eq_zero.mp (show ((2*a-m)*(m-2*u))*(a+m) = 0 by
    linear_combination hd/4)).resolve_right hk
  have hm : m = 2*u := by
    rcases mul_eq_zero.mp hf with he|he
    · have ha := (mul_eq_zero.mp (show u*a = 0 by
        linear_combination h.da/4 + a*he/2)).resolve_left hu
      exact (hk (by linear_combination 3*ha-he)).elim
    exact sub_eq_zero.mp he
  subst m
  refine ⟨?_,rfl⟩
  rcases mul_eq_zero.mp (show a*(a-2*u) = 0 by linear_combination -h.da/4) with ha|ha
  · exact ha
  have hz := sub_eq_zero.mp ha
  subst a
  have hq := h.q
  unfold quart at hq
  ring_nf at hq
  simp only [show j^4 = 1 by rw [show 4=2*2 by rfl,pow_mul,hj];norm_num,hj] at hq
  exact (pow_ne_zero 4 hu (by linear_combination -hq/1152)).elim

private theorem other (h : atJ (-m) u a m j) (hu : u ≠ 0)
    (hk : a+m ≠ 0) (hj : j^2 = -1) : a = u ∧ m = 2*u := by
  have hd := angular_eq h hj
  have hj4 : j^4 = 1 := by rw [show 4=2*2 by rfl,pow_mul,hj];norm_num
  rcases mul_eq_zero.mp (show (4*a-m)*(u-a) = 0 by linear_combination h.da) with ha|ha
  · have hm : m = 4*a := by linear_combination -ha
    subst m
    have hn : a ≠ 0 := fun he => hk (by rw [he]; ring)
    have hh := (mul_eq_zero.mp (show a^2*(5*a-2*u) = 0 by
      linear_combination -hd/144)).resolve_left (pow_ne_zero _ hn)
    have he : a = 2*u/5 := by linear_combination hh/5
    subst a
    have hq := h.q
    unfold quart at hq
    ring_nf at hq
    simp only [hj4,hj] at hq
    exact (pow_ne_zero 4 hu (by linear_combination 625*hq/152320)).elim
  have he := (sub_eq_zero.mp ha).symm
  subst a
  refine ⟨rfl,?_⟩
  by_contra hn
  have hm := sub_ne_zero.mpr hn
  have h₂ := (mul_eq_zero.mp (show (m-2*u)*(7*m^2-4*u^2) = 0 by
    linear_combination -hd/2)).resolve_left hm
  have hq := h.q
  unfold quart at hq
  ring_nf at hq
  simp only [hj4,hj] at hq
  have h₃ := (mul_eq_zero.mp (show
      (m-2*u)*(7*m^3+14*m^2*u+64*m*u^2+48*u^3) = 0 by
    linear_combination hq/2)).resolve_left hm
  have h₁ := (mul_eq_zero.mp (show u^2*(17*m+14*u) = 0 by
    linear_combination (h₃-(m+2*u)*h₂)/4)).resolve_left (pow_ne_zero _ hu)
  exact pow_ne_zero 2 hu (by linear_combination (289*h₂-7*(17*m-14*u)*h₁)/216)

theorem rotating (h : Fixed x u v a b s m) (hu : u ≠ 0) (hb : b ≠ 0) :
    Shapes x u v a b s := by
  have hv := (mul_eq_zero.mp (show b*(v^2+u^2) = 0 by
    linear_combination u*h.dt-v*h.dp)).resolve_left hb
  obtain ⟨j,rfl⟩ : ∃ j, v = -j*u := ⟨-(v/u),by rw [neg_neg,div_mul_cancel₀ _ hu]⟩
  have hj : j^2 = -1 := by
    apply add_eq_zero_iff_eq_neg.mp
    exact (mul_eq_zero.mp (show (j^2+1)*u^2 = 0 by linear_combination hv)).resolve_right
      (pow_ne_zero _ hu)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (b-j*(a+m))*u = 0 by linear_combination h.dt)).resolve_right hu)
  subst b
  have hk := right_ne_zero_of_mul hb
  have hs : s = -m*(j*(a+m)) := by linear_combination h.db
  subst s
  refine .inr (.inl ⟨j,by linear_combination hj,by ring,?_⟩)
  rcases mul_eq_zero.mp (show x*(x+m) = 0 by linear_combination h.dx) with hx|hx
  · subst x
    obtain ⟨rfl,rfl⟩ := centred h hu hk hj
    exact ⟨by ring,by ring,by ring⟩
  have hx' := add_eq_zero_iff_eq_neg.mp hx
  subst x
  obtain ⟨rfl,rfl⟩ := other h hu hk hj
  exact ⟨by ring,by ring,by ring⟩

theorem classify (h : Fixed x u v a b s m) : Shapes x u v a b s := by
  by_cases hu : u = 0
  · subst u; exact h.absent
  by_cases hb : b = 0
  · subst b; exact h.constant hu
  exact h.rotating hu hb

end Fixed
end

end QS.Conic20
