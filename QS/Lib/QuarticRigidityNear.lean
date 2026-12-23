module

public import QS.Lib.QuarticRigidityGrowth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Arithmetic of leading forms. Both sides can vanish, so a second
differentiation also covers the exceptional exponent -θ. -/

@[expose] public section

namespace QS.Quartic.Pole.Place

open MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]
  {D : K → K} {I x T : K}

def Near (v : Place D I x T) (f g : K) (p : ℚ) : Prop :=
  v.Bound f p ∧ v.Lower (f-g) p

variable {v : Place D I x T} {f g a b : K} {p q r : ℚ}

theorem exact_deg (v : Place D I x T) (hf : f ≠ 0) : v.Exact f (v.deg f) := ⟨hf,rfl⟩

theorem Exact.diff [CharZero K] (h : v.Exact f r) (hf : f ∈ v.L) (hr : r ≠ 0) :
    v.Exact (D f) (r+v.θ) := by
  have he : v.order f = -r := by rw [← h.2,deg,neg_neg]
  obtain ⟨hn,ho⟩ := v.hp.ord_deriv v.ho v.hk hf h.1 (by rwa [he, neg_ne_zero])
  exact ⟨hn,by rw [deg,ho,he]; ring⟩

theorem Lower.diff [CharZero K] (h : v.Lower f p) (hD : IsRealDeriv D) (hf : f ∈ v.L) :
    v.Lower (D f) (p+v.θ) := by
  obtain ⟨s,hs,hb⟩ := h.exists_bound
  exact (Place.diff hD hf hb).lt (by linarith)

theorem Bound.neg (h : v.Bound f p) : v.Bound (-f) p := v.ho.ge_neg h

theorem Bound.scale [CharZero K] (h : v.Bound f p) (r : ℚ) : v.Bound ((r:K)*f) p := by
  simpa only [zero_add] using (v.rat r).mul h

theorem Lower.scale [CharZero K] (h : v.Lower f p) (r : ℚ) : v.Lower ((r:K)*f) p := by
  simpa only [zero_add] using h.mul_left (v.rat r)

theorem Exact.scale [CharZero K] (h : v.Exact f p) (hr : r ≠ 0) : v.Exact ((r:K)*f) p := by
  simpa only [zero_add] using (v.exact_rat hr).mul h

theorem Bound.near (h : v.Bound f p) : v.Near f f p :=
  ⟨h,by rw [sub_self]; exact Lower.zero _ _⟩

theorem Lower.near (h : v.Lower f p) : v.Near f 0 p :=
  ⟨h.bound,by rw [sub_zero]; exact h⟩

theorem Near.bound (h : v.Near f g p) : v.Bound g p := by
  simpa only [sub_sub_cancel] using h.1.sub h.2.bound

theorem Near.symm (h : v.Near f g p) : v.Near g f p :=
  ⟨h.bound, by simpa only [neg_sub] using h.2.neg⟩

theorem Near.trans (h : v.Near f g p) (ha : v.Near g a p) : v.Near f a p :=
  ⟨h.1, by convert h.2.add ha.2 using 1; ring⟩

theorem Near.add (h : v.Near f g p) (ha : v.Near a b p) : v.Near (f+a) (g+b) p :=
  ⟨h.1.add ha.1, by convert h.2.add ha.2 using 1; ring⟩

theorem Near.sub (h : v.Near f g p) (ha : v.Near a b p) : v.Near (f-a) (g-b) p :=
  ⟨h.1.sub ha.1, by convert h.2.sub ha.2 using 1; ring⟩

theorem Near.mul (h : v.Near f g p) (ha : v.Near a b q) : v.Near (f*a) (g*b) (p+q) :=
  ⟨h.1.mul ha.1, by convert (h.2.mul ha.1).add (ha.2.mul_left h.bound) using 1; ring⟩

theorem Near.sq (h : v.Near f g p) : v.Near (f^2) (g^2) (2*p) := by
  rw [pow_two, pow_two, two_mul]
  exact h.mul h

theorem Near.scale [CharZero K] (h : v.Near f g p) (r : ℚ) : v.Near ((r:K)*f) ((r:K)*g) p :=
  ⟨h.1.scale r, by rw [← mul_sub]; exact h.2.scale r⟩

theorem Near.diff [CharZero K] (h : v.Near f g p) (hD : IsRealDeriv D) (hf : f ∈ v.L) :
    v.Near (D f) (-(p:K) * v.u * g) (p+v.θ) := by
  refine ⟨Place.diff hD hf h.1, ?_⟩
  convert (leading hD hf h.1).sub ((h.2.mul v.exact_u.bound).scale p) using 1
  ring

theorem Near.lower (h : v.Near f g p) (hf : v.Lower f p) : v.Lower g p := by
  simpa only [sub_sub_cancel] using hf.sub h.2

theorem Near.transfer (h : v.Near f g p) (hg : v.Exact g p) : v.Exact f p :=
  hg.of_near h.2

theorem Exact.lower_left (h : v.Exact f p) (hl : v.Lower (f*g) (p+q)) : v.Lower g q := by
  by_cases hg : g = 0
  · exact Or.inl hg
  have ha := h.mul (v.exact_deg hg)
  have hb := hl.resolve_left ha.1
  rw [ha.2] at hb
  exact Or.inr (by linarith)

end

end QS.Quartic.Pole.Place
