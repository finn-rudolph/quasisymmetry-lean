module

public import QS.Lib.QuarticRigidityPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Reversed order at a place. A term of size at most r can be
differentiated by raising its size by θ. When working at the top
size, differentiation multiplies by -r u, even if the actual term
is smaller than the bound. -/

@[expose] public section

namespace QS.Quartic.Pole

open MomentField

noncomputable section

variable {K : Type*} [Field K] [Algebra ℝ K]
  {D : K → K} {I x T : K}

namespace Place

def deg (v : Place D I x T) (f : K) : ℚ := -v.order f

def Bound (v : Place D I x T) (f : K) (r : ℚ) : Prop := OrdGe v.order f (-r)

def Lower (v : Place D I x T) (f : K) (r : ℚ) : Prop := f = 0 ∨ v.deg f < r

def Exact (v : Place D I x T) (f : K) (r : ℚ) : Prop := f ≠ 0 ∧ v.deg f = r

variable {v : Place D I x T} {f g a b : K} {p q r : ℚ}

theorem Bound.zero (v : Place D I x T) (r : ℚ) : v.Bound 0 r := OrdGe.zero _

theorem Lower.zero (v : Place D I x T) (r : ℚ) : v.Lower 0 r := Or.inl rfl

theorem Bound.mono (h : v.Bound f r) (hr : r ≤ p) : v.Bound f p :=
  OrdGe.mono h (neg_le_neg hr)

theorem Bound.lt (h : v.Bound f r) (hr : r < p) : v.Lower f p := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr (by unfold deg; linarith)

theorem Bound.add (h : v.Bound f r) (g' : v.Bound g r) : v.Bound (f+g) r := v.ho.ge_add h g'

theorem Bound.sub (h : v.Bound f r) (g' : v.Bound g r) : v.Bound (f-g) r := v.ho.ge_sub h g'

theorem Bound.mul (h : v.Bound f r) (g' : v.Bound g p) : v.Bound (f*g) (r+p) := by
  unfold Bound
  rw [neg_add]
  exact v.ho.ge_mul h g'

theorem Bound.pow (h : v.Bound f r) (n : ℕ) : v.Bound (f^n) (n*r) := by
  unfold Bound
  rw [← mul_neg]
  exact v.ho.ge_pow h n

theorem Bound.le (h : v.Bound f r) (hf : f ≠ 0) : v.deg f ≤ r := by
  have hs := (show OrdGe _ _ _ from h).resolve_left hf
  unfold deg
  linarith

theorem Lower.bound (h : v.Lower f r) : v.Bound f r := by
  rcases h with h | h
  · exact Or.inl h
  · unfold deg at h
    exact Or.inr (by linarith)

theorem Lower.mono (h : v.Lower f r) (hr : r ≤ p) : v.Lower f p :=
  Or.imp_right (fun e => lt_of_lt_of_le e hr) h

theorem Lower.exists_bound (h : v.Lower f r) : ∃ s < r, v.Bound f s := by
  rcases h with h | h
  · exact ⟨r-1, by linarith, Or.inl h⟩
  · exact ⟨v.deg f,h,Or.inr (by simp [deg])⟩

theorem Lower.neg (h : v.Lower f r) : v.Lower (-f) r := by
  obtain ⟨s,hs,hb⟩ := h.exists_bound
  exact Bound.lt (v.ho.ge_neg hb) hs

theorem Lower.add (h : v.Lower f r) (hg : v.Lower g r) : v.Lower (f+g) r := by
  obtain ⟨s,hs,hb⟩ := h.exists_bound
  obtain ⟨t,ht,hc⟩ := hg.exists_bound
  exact ((hb.mono (le_max_left s t)).add (hc.mono (le_max_right s t))).lt (max_lt hs ht)

theorem Lower.sub (h : v.Lower f r) (hg : v.Lower g r) : v.Lower (f-g) r := by
  rw [sub_eq_add_neg]
  exact h.add hg.neg

theorem Lower.mul (h : v.Lower f r) (hg : v.Bound g p) : v.Lower (f*g) (r+p) := by
  obtain ⟨s,hs,hb⟩ := h.exists_bound
  exact (hb.mul hg).lt (by linarith)

theorem Lower.mul_left (h : v.Lower f r) (hg : v.Bound g p) : v.Lower (g*f) (p+r) := by
  rw [mul_comm, add_comm]
  exact h.mul hg

theorem Exact.bound (h : v.Exact f r) : v.Bound f r := by
  rw [← h.2]
  exact Or.inr (by simp [deg])

theorem Exact.not_lower (h : v.Exact f r) (hl : v.Lower f r) : False :=
  (lt_irrefl r) (h.2 ▸ hl.resolve_left h.1)

theorem Exact.mul (h : v.Exact f p) (hg : v.Exact g q) : v.Exact (f*g) (p+q) :=
  ⟨mul_ne_zero h.1 hg.1, by rw [← h.2, ← hg.2]; unfold deg; rw [v.ho.mul _ _ h.1 hg.1]; ring⟩

theorem Exact.pow (h : v.Exact f r) (n : ℕ) : v.Exact (f^n) (n*r) :=
  ⟨pow_ne_zero n h.1, by rw [← h.2]; unfold deg; rw [v.ho.pow h.1]; ring⟩

theorem Exact.add (h : v.Exact f r) (hg : v.Lower g r) : v.Exact (f+g) r := by
  obtain ⟨s,hs,hb⟩ := hg.exists_bound
  have he := v.ho.add_exact h.1 (show v.order f = -r by rw [← h.2]; simp [deg])
    hb (neg_lt_neg hs)
  exact ⟨he.1, by rw [deg, he.2, neg_neg]⟩

theorem Exact.of_near (h : v.Exact f r) (hg : v.Lower (g-f) r) : v.Exact g r := by
  simpa only [add_sub_cancel] using h.add hg

theorem exact_u (v : Place D I x T) : v.Exact v.u v.θ :=
  ⟨v.hp.u_ne, by rw [deg,v.hp.u_ord,neg_neg]⟩

variable [CharZero K]

theorem exact_rat (v : Place D I x T) (hr : r ≠ 0) : v.Exact (r : K) 0 := by
  obtain ⟨hne,ho⟩ := IsPowerRule.ord_ratCast v.hk hr
  exact ⟨hne,by rw [deg,ho,neg_zero]⟩

theorem rat (v : Place D I x T) (r : ℚ) : v.Bound (r : K) 0 := by
  by_cases hr : r = 0
  · rw [hr,Rat.cast_zero]; exact Bound.zero _ _
  · exact (v.exact_rat hr).bound

omit [CharZero K] in
theorem const (v : Place D I x T) (r : ℝ) : v.Bound (algebraMap ℝ K r) 0 := by
  by_cases hz : algebraMap ℝ K r = 0
  · exact Or.inl hz
  · exact Or.inr (by rw [v.hk _ (IntermediateField.algebraMap_mem _ _) hz, neg_zero])

theorem diff (hD : IsRealDeriv D) (hf : f ∈ v.L) (h : v.Bound f p) :
    v.Bound (D f) (p+v.θ) := by
  unfold Bound
  rw [show -(p+v.θ) = -p-v.θ by ring]
  exact v.hp.ordGe_deriv v.ho v.hk hD.zero hf h

theorem leading (hD : IsRealDeriv D) (hf : f ∈ v.L) (h : v.Bound f p) :
    v.Lower (D f + (p : K) * v.u * f) (p+v.θ) := by
  by_cases hz : f = 0
  · rw [hz,hD.zero,mul_zero,add_zero]; exact Lower.zero _ _
  rcases (h.le hz).eq_or_lt with he | he
  · have hr := v.hp.rule f hf hz
    have hp : v.order f = -p := by rw [← he, deg, neg_neg]
    rw [hp, Rat.cast_neg, neg_mul, neg_mul, sub_neg_eq_add] at hr
    have hb : v.Bound (D f + (p : K) * v.u * f) (p+v.θ-v.σ) := by
      unfold Bound
      rw [show -(p+v.θ-v.σ) = -p-v.θ+v.σ by ring]
      exact hr
    exact hb.lt (by linarith [v.hp.sigma_pos])
  · have hb : v.Bound f (v.deg f) := Or.inr (by simp [deg])
    exact ((diff hD hf hb).lt (by linarith)).add
      ((((v.rat p).mul v.exact_u.bound).mul hb).lt (by linarith))

end Place

end

end QS.Quartic.Pole
