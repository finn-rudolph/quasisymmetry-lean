module

public import QS.Proofs.AlgFastConicResolve
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Read the p chart of the original residue. No algebraicity
assumption is needed on its coordinates. The sign of an isotropic
point is complex because it satisfies j² = -1. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch IndependentClock

variable {R : Subalgebra ℂ Germ} {L : Type} [Field L] [Algebra ℂ L]
  {π : R.toSubring →+* L} {e : Germ} {y : ℕ → L} {w : Polar}
  {v : Place w.k w.G} {z : Germ} {a : L}

section
variable {k G : Germ} {v' : Place k G}

theorem Seen.atVal (h : Seen π z a) (c : Centre v'.V π) {b : ℂ}
    (hb : a = algebraMap ℂ L b) : v'.At z b :=
  v'.small_iff.mpr (((h.sub (Seen.scalar c b)).small c).mpr (sub_eq_zero.mpr hb))

theorem Seen.vanish (h : Seen π z a) (c : Centre v'.V π) (ha : a = 0) : v'.Small z :=
  v'.small_iff.mpr ((h.small c).mpr ha)

end

structure Ratios (π : R.toSubring →+* L) (v : Place w.k w.G) (y : ℕ → L) : Prop where
  finite : FiniteFace w v
  x : Seen π w.x (y 4/y 5)
  t : Seen π w.v (y 12/y 5)
  a : Seen π w.a (y 40/y 5)
  b : Seen π w.B (y 41/y 5)
  s : Seen π w.S (y 42/y 5^2)

theorem View.ratios (q : View π w e y) (c : Centre v.V π) (hp : y 5 ≠ 0) :
    Ratios π v y := by
  obtain ⟨hn,r⟩ := q.finite_p hp
  have hr {u : Germ} {i : ℕ} (hi : i ≠ 42) (hu : Seen π (w.c*u) (Slice.chart y 5 i)) :
      Seen π (u*w.c) (y i/y 5) := by
    rw [mul_comm,div_eq_inv_mul]
    simpa only [Slice.chart,hi,↓reduceIte,pow_one] using hu
  have hs : Seen π w.S (y 42/y 5^2) := by
    rw [Polar.S,mul_comm,div_eq_inv_mul,← inv_pow]
    exact r.s
  have hx := hr (by decide) r.x
  have ht := hr (by decide) r.t
  have ha := hr (by decide) r.a
  have hb := hr (by decide) r.b
  exact ⟨⟨hn,r.zero.vanish c rfl,hx.mem c,ht.mem c,ha.mem c,hb.mem c,hs.mem c⟩,
    hx,ht,ha,hb,hs⟩

namespace Ratios

variable (q : Ratios π v y) (c : Centre v.V π)
include q c

theorem isotropic [CharZero L] (hp : y 5 ≠ 0) (g : Shell.IsotropicCone y) :
    Face w v := by
  obtain ⟨j,hj,ht,hb,ha,hs⟩ := g
  obtain ⟨k,hk,hj'⟩ := sign hj
  let u : Signed w := ⟨q.finite.hp,k,hk⟩
  have hm : Seen π u.J j := hj' ▸ Seen.scalar c k
  have h₂ := Seen.two π
  have h₄ := Seen.four π
  have hi : Seen π (2:Germ)⁻¹ (2:L)⁻¹ := h₂.inv (by norm_num)
  refine .iso u q.finite ⟨q.t.atVal c ?_,(q.b.sub (hm.mul (q.a.add h₂))).vanish c ?_,
    ?_,(((h₄.mul q.a).add (q.a.mul q.x)).add q.x).vanish c ?_⟩
  · change y 12/y 5 = algebraMap ℂ L (-k)
    rw [map_neg,hj',div_eq_iff hp]
    linear_combination ht
  · field_simp
    linear_combination hb
  · rw [div_eq_mul_inv]
    apply (q.s.sub (hm.mul (((((q.x.mul ((Seen.one π).add q.a)).mul hi).add
      (h₂.mul q.a)).sub (h₂.mul (q.a.pow 2))).sub h₄))).vanish c
    field_simp
    linear_combination hs
  · field_simp
    linear_combination ha

theorem straight [CharZero L] (hp : y 5 ≠ 0) (hb : y 41 = 0) (hs : y 42 = 0)
    (hg : (y 4 = 0 ∧ y 40 = 0 ∧ y 12^2 = y 5^2) ∨
      (y 4 = 0 ∧ 3*y 40 = 2*y 5 ∧ 117*y 12^2+145*y 5^2 = 0) ∨
      (y 4 = y 5 ∧ y 40 = y 5 ∧ y 12 = 0)) : Face w v := by
  have hB := q.b.vanish c (by rw [hb,zero_div])
  have hS := q.s.vanish c (by rw [hs,zero_div])
  rcases hg with ⟨hx,ha,ht⟩|⟨hx,ha,ht⟩|⟨hx,ha,ht⟩
  · refine .angle q.finite ⟨q.x.vanish c (by rw [hx,zero_div]),q.a.vanish c
      (by rw [ha,zero_div]),hS.add hB.two,?_⟩
    have h₂ := Seen.two π
    apply (((q.b.add (h₂.mul q.t)).pow 2).sub (h₂.mul ((Seen.one π).add (q.t.pow 2)))).vanish c
    rw [hb,zero_div,zero_add,mul_pow,div_pow,ht,div_self (pow_ne_zero _ hp)]
    norm_num
  · refine .stationary q.finite (.inl ⟨q.x.atVal c (by rw [hx,zero_div,map_zero]),
      q.a.atVal c ?_,(q.t.pow 2).atVal c ?_,hB,hS⟩)
    · rw [map_div₀,map_ofNat,map_ofNat]
      field_simp
      linear_combination ha
    rw [map_div₀,map_neg,map_ofNat,map_ofNat]
    field_simp
    linear_combination ht
  exact .stationary q.finite (.inr ⟨q.x.atVal c (by rw [hx,div_self hp,map_one]),
    q.a.atVal c (by rw [ha,div_self hp,map_one]),
    (q.t.pow 2).atVal c (by rw [ht,zero_div,map_zero]; norm_num),hB,hS⟩)

end Ratios
end

/-! Change pivots on the actual residue to read the vertical
line and the two isolated axes, including the point on the pure
beta axis. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch IndependentClock

namespace View

variable {R : Subalgebra ℂ Germ} {L : Type} [Field L] [Algebra ℂ L]
  {π : R.toSubring →+* L} {e : Germ} {y : ℕ → L} {w : Polar}
  {v : Place w.k w.G} (q : View π w e y) (c : Centre v.V π)

omit [Algebra ℂ L] in
private theorem active (hn : ∃ i ∈ Slice.weights, y i = 1) :
    y 4 ≠ 0 ∨ y 5 ≠ 0 ∨ y 12 ≠ 0 ∨ y 40 ≠ 0 ∨ y 41 ≠ 0 := by
  by_contra! h
  obtain ⟨hx,hp,ht,ha,hb⟩ := h
  simp [Slice.weights,hx,hp,ht,ha,hb] at hn

private theorem linear {z : Germ} {i j : ℕ} (hz : y i = 0)
    {r : Germ} (h : Seen π (r⁻¹*z) (Slice.chart y j i)) (c : Centre v.V π) :
    v.Small (z/r) := by
  rw [div_eq_inv_mul]
  exact h.vanish c (by simp only [Slice.chart,hz,mul_zero])

private theorem quadratic {z r : Germ} {j : ℕ} (hz : y 42 = 0)
    (h : Seen π (r⁻¹^2*z) (Slice.chart y j 42)) (c : Centre v.V π) :
    v.Small (z/r^2) := by
  rw [div_eq_inv_mul,← inv_pow]
  exact h.vanish c (by simp only [Slice.chart,hz,mul_zero])

include q c

theorem vertical_at {r : Germ} {j : ℕ} (hr : Seen π (e*r) (y j)) (hn : y j ≠ 0)
    (g : Shell.VerticalCone y) : Vertical w v r := by
  obtain ⟨hx,hp,ht,hs⟩ := g
  obtain ⟨hn',u⟩ := q.pivot hr hn
  refine ⟨hn',u.zero.vanish c rfl,linear hx u.x c,linear ht u.t c,linear hp u.p c,
    ?_,?_,?_,?_⟩
  · rw [div_eq_inv_mul]; exact u.a.mem c
  · rw [div_eq_inv_mul]; exact u.b.mem c
  · rw [div_eq_inv_mul,← inv_pow]; exact u.s.mem c
  rw [div_eq_inv_mul,div_eq_inv_mul,← inv_pow]
  apply ((u.s.pow 2).add ((Seen.four π).mul (u.a.pow 4))).vanish c
  change ((y j)⁻¹^2*y 42)^2+4*((y j)⁻¹^1*y 40)^4 = 0
  linear_combination (y j)⁻¹^4*hs

theorem vertical (hn : ∃ i ∈ Slice.weights, y i = 1) (g : Shell.VerticalCone y) :
    Face w v := by
  by_cases ha : y 40 ≠ 0
  · exact .alpha (q.vertical_at c q.a ha g)
  have he := not_not.mp ha
  have hb := (((active hn).resolve_left (not_not.mpr g.1)).resolve_left
    (not_not.mpr g.2.1)).resolve_left (not_not.mpr g.2.2.1)
  have hu := hb.resolve_left ha
  exact .beta (q.vertical_at c q.b hu g) (linear he (q.pivot q.b hu).2.a c)

theorem tilt (hn : ∃ i ∈ Slice.weights, y i = 1)
    (hp : y 5 = 0) (ht : y 12 = 0) (ha : y 40 = 0) (hb : y 41 = 0)
    (hs : y 42 = 0) : Face w v := by
  have hx : y 4 ≠ 0 := by
    simpa [hp,ht,ha,hb] using active hn
  obtain ⟨hn',u⟩ := q.pivot q.x hx
  exact .tilt ⟨hn',u.zero.vanish c rfl,linear ht u.t c,linear hp u.p c,linear ha u.a c,
    linear hb u.b c,quadratic hs u.s c⟩

theorem isolated (hn : ∃ i ∈ Slice.weights, y i = 1)
    (hp : y 5 = 0) (hx : y 4 = 0) (ha : y 40 = 0) (hb : y 41 = 0)
    (hs : y 42 = 0) : Face w v := by
  have ht : y 12 ≠ 0 := by
    simpa [hp,hx,ha,hb] using active hn
  obtain ⟨hn',u⟩ := q.pivot q.t ht
  exact .isolated ⟨hn',u.zero.vanish c rfl,linear hx u.x c,linear hp u.p c,linear ha u.a c,
    linear hb u.b c,quadratic hs u.s c⟩

theorem iso [CharZero L] (hn : ∃ i ∈ Slice.weights, y i = 1) (g : Shell.IsotropicCone y) :
    Face w v := by
  by_cases hp : y 5 ≠ 0
  · exact (q.ratios c hp).isotropic c hp g
  have he := not_not.mp hp
  obtain ⟨j,hj,ht,hb,ha,hs⟩ := g
  rw [he,mul_zero,add_zero] at ht
  rw [he,mul_zero,add_zero,mul_zero,add_zero] at ha
  rcases mul_eq_zero.mp ha with hx|ha
  · refine q.vertical c hn ⟨hx,he,ht,?_⟩
    rw [hx,he] at hs
    have hh : y 42 = -2*j*y 40^2 := by linear_combination hs/2
    rw [hh]
    linear_combination 4*y 40^4*hj
  rw [ha,he] at hb hs
  exact q.tilt c hn he ht ha (by linear_combination hb) (by linear_combination hs/2)

end View
end

/-! Both principal tests follow from the same classification at
the original place. In a finite chart the only alternatives are
vanishing angular speed and isotropic norm. This is stronger than the
requested moving test, which also assumes the conic equations. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch Pressure IndependentClock

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G}

theorem faces (h : ParticularAlg.Chart d J s) (v : Place (polar h).k (polar h).G) :
    Face (polar h) v := by
  obtain ⟨e,q⟩ := patch h v
  obtain ⟨L,_,_,_,y,c,r,hn,g⟩ := q.resolve
  let := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  rcases g with hv|hi|⟨hb,hs,⟨hx,hp,ha⟩|⟨ht,hp,ha⟩|⟨hp,hg⟩⟩
  · exact r.vertical c hn hv
  · exact r.iso c hn hi
  · exact r.isolated c hn hp hx ha hb hs
  · exact r.tilt c hn hp ht ha hb hs
  exact (r.ratios c hp).straight c hp hb hs hg

theorem finite_choice (f : FiniteFace (polar h) v) :
    v.Small (1+(polar h).v^2) ∨ v.Small (polar h).B := by
  obtain ⟨L,_,_,π,y,c,r,_,g⟩ := (at_p f).resolve
  have hp : y 5 = 1 := by
    have hu := r.p.sub (Seen.one π)
    apply sub_eq_zero.mp
    apply (hu.small c).mp
    rw [(polar h).cp f.hp,sub_self,map_zero]
    exact zero_lt_one
  rcases g with ⟨_,hu,_⟩|⟨j,hj,ht,_⟩|⟨hb,_⟩
  · exact (one_ne_zero (hp.symm.trans hu)).elim
  · left
    rw [Polar.v,mul_comm]
    apply ((Seen.one π).add (r.t.pow 2)).vanish c
    rw [hp,mul_one] at ht
    linear_combination hj+(y 12-j)*ht
  right
  rw [Polar.B,mul_comm]
  exact r.b.vanish c hb

end

end QS.Conic20
