module

public import QS.Lib.ClockMixedJetRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Agreement below an order and change at that order. Euler
differentiation preserves the order. The product rule for change
uses only constant terms, even on a nonconstant background. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

variable {p q r s : Polynomial ℂ} {m : ℕ} {a b d f : ℂ}

def Agree (m : ℕ) (p q : Polynomial ℂ) := X^m ∣ p-q

theorem agree_iff : Agree m p q ↔ ∀ i < m, p.coeff i = q.coeff i := by
  simp only [Agree,Polynomial.X_pow_dvd_iff,Polynomial.coeff_sub,sub_eq_zero]

theorem coeff_flow (p : Polynomial ℂ) (i : ℕ) :
    (flow p).coeff i = -(i:ℂ)*p.coeff i := by
  cases i with
  | zero => simp [flow]
  | succ i =>
    rw [flow,Polynomial.coeff_neg,Polynomial.coeff_X_mul,Polynomial.coeff_derivative,
      Nat.cast_succ]
    ring

namespace Agree

theorem at_lt (h : Agree m p q) {i : ℕ} (hi : i < m) : p.coeff i = q.coeff i :=
  agree_iff.mp h i hi

theorem refl (m : ℕ) (p : Polynomial ℂ) : Agree m p p :=
  agree_iff.mpr fun _ _ => rfl

theorem symm (h : Agree m p q) : Agree m q p :=
  agree_iff.mpr fun _ hi => (h.at_lt hi).symm

theorem trans (h : Agree m p q) (l : Agree m q r) : Agree m p r :=
  agree_iff.mpr fun _ hi => (h.at_lt hi).trans (l.at_lt hi)

theorem mono (h : Agree m p q) {i : ℕ} (hi : i ≤ m) : Agree i p q :=
  agree_iff.mpr fun _ hj => h.at_lt (hj.trans_le hi)

theorem step (h : Agree m p q) (he : p.coeff m = q.coeff m) : Agree (m+1) p q := by
  refine agree_iff.mpr fun i hi => ?_
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
  · exact h.at_lt hh
  exact he

theorem add (h : Agree m p q) (l : Agree m r s) : Agree m (p+r) (q+s) :=
  agree_iff.mpr fun _ hi => by rw [Polynomial.coeff_add,Polynomial.coeff_add,h.at_lt hi,l.at_lt hi]

theorem sub (h : Agree m p q) (l : Agree m r s) : Agree m (p-r) (q-s) :=
  agree_iff.mpr fun _ hi => by rw [Polynomial.coeff_sub,Polynomial.coeff_sub,h.at_lt hi,l.at_lt hi]

theorem neg (h : Agree m p q) : Agree m (-p) (-q) :=
  agree_iff.mpr fun _ hi => by rw [Polynomial.coeff_neg,Polynomial.coeff_neg,h.at_lt hi]

theorem mul (h : Agree m p q) (l : Agree m r s) : Agree m (p*r) (q*s) := by
  unfold Agree at *
  rw [show p*r-q*s = (p-q)*r+q*(r-s) by ring]
  exact dvd_add (dvd_mul_of_dvd_left h _) (dvd_mul_of_dvd_right l _)

theorem pow (h : Agree m p q) (i : ℕ) : Agree m (p^i) (q^i) := by
  induction i with
  | zero => simp only [pow_zero]; exact refl _ _
  | succ i ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem D (h : Agree m p q) : Agree m (flow p) (flow q) :=
  agree_iff.mpr fun _ hi => by rw [coeff_flow,coeff_flow,h.at_lt hi]

theorem zero (h : X^m ∣ p) : Agree m p 0 := by rwa [Agree,sub_zero]

theorem dv (h : Agree m p 0) : X^m ∣ p := by rwa [Agree,sub_zero] at h

theorem lead (h : Agree m p q) (r : Polynomial ℂ) :
    ((p-q)*r).coeff m = (p.coeff m - q.coeff m)*r.coeff 0 := by
  rw [← Polynomial.coeff_sub]
  obtain ⟨k,hk⟩ := h
  rw [hk,mul_assoc]
  have hc (z : Polynomial ℂ) : (X^m*z).coeff m = z.coeff 0 := by
    simpa using Polynomial.coeff_X_pow_mul z m 0
  rw [hc,hc]
  simp [Polynomial.coeff_zero_eq_eval_zero]

theorem product (h : Agree m p q) (l : Agree m r s) (hm : 0 < m) :
    (p*r).coeff m - (q*s).coeff m =
    p.coeff 0 * (r.coeff m - s.coeff m) + (p.coeff m - q.coeff m) * r.coeff 0 := by
  rw [← Polynomial.coeff_sub,show p*r-q*s=(r-s)*q+(p-q)*r by ring,Polynomial.coeff_add,
    l.lead,h.lead,h.at_lt hm,mul_comm (r.coeff m - s.coeff m)]

end Agree

/-- Two series have common constant a and differ by d at order m. -/
structure Change (m : ℕ) (p q : Polynomial ℂ) (a d : ℂ) : Prop where
  pos : 0 < m
  same : Agree m p q
  first : p.coeff 0 = a
  diff : p.coeff m - q.coeff m = d

namespace Change

theorem self (hm : 0 < m) (p : Polynomial ℂ) : Change m p p (p.coeff 0) 0 :=
  ⟨hm,Agree.refl _ _,rfl,sub_self _⟩

theorem number (hm : 0 < m) (a : ℂ) : Change m (C a) (C a) a 0 :=
  ⟨hm,Agree.refl _ _,by simp,sub_self _⟩

theorem add (h : Change m p q a d) (l : Change m r s b f) :
    Change m (p+r) (q+s) (a+b) (d+f) := by
  refine ⟨h.pos,h.same.add l.same,by rw [Polynomial.coeff_add,h.first,l.first],?_⟩
  rw [Polynomial.coeff_add,Polynomial.coeff_add,← h.diff,← l.diff]
  ring

theorem sub (h : Change m p q a d) (l : Change m r s b f) :
    Change m (p-r) (q-s) (a-b) (d-f) := by
  refine ⟨h.pos,h.same.sub l.same,by rw [Polynomial.coeff_sub,h.first,l.first],?_⟩
  rw [Polynomial.coeff_sub,Polynomial.coeff_sub,← h.diff,← l.diff]
  ring

theorem neg (h : Change m p q a d) : Change m (-p) (-q) (-a) (-d) := by
  refine ⟨h.pos,h.same.neg,by rw [Polynomial.coeff_neg,h.first],?_⟩
  rw [Polynomial.coeff_neg,Polynomial.coeff_neg,← h.diff]
  ring

theorem mul (h : Change m p q a d) (l : Change m r s b f) :
    Change m (p*r) (q*s) (a*b) (a*f+d*b) := by
  refine ⟨h.pos,h.same.mul l.same,?_,?_⟩
  · rw [← h.first,← l.first]; simp [Polynomial.coeff_zero_eq_eval_zero]
  rw [h.same.product l.same h.pos,h.first,l.first,h.diff,l.diff]

theorem square (h : Change m p q a d) : Change m (p^2) (q^2) (a^2) (2*a*d) := by
  rw [pow_two,pow_two,pow_two,show 2*a*d = a*d+d*a by ring]
  exact h.mul h

theorem D (h : Change m p q a d) : Change m (flow p) (flow q) 0 (-(m:ℂ)*d) := by
  refine ⟨h.pos,h.same.D,by simp [coeff_flow],?_⟩
  rw [coeff_flow,coeff_flow,← h.diff]
  ring

theorem more (h : Change m p q a 0) : Agree (m+1) p q :=
  h.same.step (sub_eq_zero.mp h.diff)

end Change

end
end QS.ClockCurve.Curve.Mixed.Jet
