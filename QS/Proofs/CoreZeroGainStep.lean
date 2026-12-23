module

public import QS.Proofs.CoreZeroGainWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Combine the local pressure equations, the period mean and the two transports on
one orbit. The estimate retains the additive mass at the preceding
degree so that it can also be used to propagate qualitative smallness. -/

@[expose] public section

namespace QS.CoreZero.Orbit

noncomputable section

/-- Real traces E and F, with F including the constant speed multiplier q.
H measures a conjugate pair by the norm of its positive component. -/
structure Level where
  E : Wave
  F : Wave
  H : ℝ

namespace Level

def real (v : Level) := length v.E + length v.F

def err (v : Level) := length (fun t => deriv v.E t - v.F t)

theorem nonneg (v : Level) : 0 ≤ v.real := add_nonneg (pos _) (pos _)

/-- Inequalities using no higher jet. Only the mean of E occurs. -/
structure Bounds (v : Level) (C a k L M : ℝ) : Prop where
  loopE : Loop v.E (deriv v.E)
  loopF : Loop v.F (deriv v.F)
  nonneg : 0 ≤ v.H
  full : M ≤ C*(L+v.H+v.real)
  shear : a^2*v.H ≤ C*L
  trace : k^2*length v.E ≤ C*L
  linear : ∃ r, length (fun t => k*v.F t + r*v.E t) ≤ C*(L+k*(a+k)*M)
  mean : |total v.E| ≤ C*(L+(a+k)*M)
  first : v.err ≤ C*(L+(a+k)*M)

/-- The second transport estimate and the positive projection of the seventh row,
with all non-dominant terms still retained. -/
structure Next (v w : Level) (C a k L M N ε : ℝ) : Prop where
  second : length (deriv v.F) ≤ C*L + ε*(M + (a+k)*k*length w.E)
  lift : v.H ≤ C*(L+v.real+a^2*N) + ε*M

variable {v w : Level} {C a k L M N ε : ℝ}

theorem Bounds.weight (h : v.Bounds C a k L M)
    (hc : 0 < C) (ha : 0 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ L)
    (s : a+k ≤ 1) (small : 2*(factor C*(a+k)*C) ≤ 1) :
    (a+k)*k*length v.E ≤ weightCost C * L := by
  obtain ⟨r,hr⟩ := h.linear
  have t := weighted k r h.loopE h.loopF.base
  rw [abs_of_nonneg hk] at t
  refine weight_bound ha hk s hc hl h.nonneg (pos _) (pos _) small h.full h.shear h.trace
    (t.trans ?_)
  rw [factor,mul_assoc transportCost]
  apply mul_le_mul_of_nonneg_left _ cost_pos.le
  have b : k*(C*(L+(a+k)*M)) ≤ C*(L+k*(a+k)*M) := by
    linarith only [mul_le_of_le_one_left (mul_nonneg hc.le hl)
      (show k ≤ 1 from (le_add_of_nonneg_left ha).trans s)]
  have f : length (fun t => deriv v.E t-v.F t) ≤ C*(L+(a+k)*M) := h.first
  linarith only [hr,(mul_le_mul_of_nonneg_left h.mean hk).trans b,
    (mul_le_mul_of_nonneg_left f hk).trans b]

def realCost (C : ℝ) := transportCost * (3*C+1+weightCost C)

theorem realCost_pos (hc : 0 < C) : 0 < realCost C := by
  have := cost_pos
  have := weightCost_pos hc
  unfold realCost
  positivity

theorem Next.real_bound (g : v.Next w C a k L M N ε)
    (h : v.Bounds C a k L M) (u : w.Bounds C a k M N)
    (hc : 0 < C) (ha : 0 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ L) (hm : 0 ≤ M)
    (s : a+k ≤ ε) (e : ε ≤ 1) (small : 2*(factor C*(a+k)*C) ≤ 1) :
    v.real ≤ realCost C*(L+ε*M) := by
  have z := u.weight hc ha hk hm (s.trans e) small
  have he : 0 ≤ ε := (add_nonneg ha hk).trans s
  have wc := weightCost_pos hc
  refine (pair h.loopE h.loopF).trans ?_
  rw [realCost,mul_assoc transportCost]
  apply mul_le_mul_of_nonneg_left _ cost_pos.le
  have t : length (fun t => deriv v.E t - v.F t) ≤ C*(L+(a+k)*M) := h.first
  have b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s hm) hc.le
  linarith only [t,h.mean,g.second,mul_le_mul_of_nonneg_left z he,b,
    hl,mul_nonneg wc.le hl,mul_nonneg hc.le (mul_nonneg he hm)]

def stepCost (C : ℝ) := C*(1 + (C+1)*(1+realCost C))

theorem stepCost_pos (hc : 0 < C) : 0 < stepCost C := by
  have := realCost_pos hc
  unfold stepCost
  positivity

theorem Next.both (g : v.Next w C a k L M N ε)
    (h : v.Bounds C a k L M) (u : w.Bounds C a k M N)
    (hc : 0 < C) (ha : 0 ≤ a) (hk : 0 ≤ k) (hl : 0 ≤ L) (hm : 0 ≤ M) (hn : 0 ≤ N)
    (s : a+k ≤ ε) (e : ε ≤ 1) (small : 2*(factor C*(a+k)*C) ≤ 1)
    (tiny : 2*(stepCost C*ε) ≤ 1) :
    M ≤ 2*stepCost C*(L+v.H) ∧ M ≤ 2*stepCost C*(L+a^2*N) := by
  have z := g.real_bound h u hc ha hk hl hm s e small
  have he : 0 ≤ ε := (add_nonneg ha hk).trans s
  have d := realCost_pos hc
  have r : M ≤ stepCost C * (L+v.H) + stepCost C*ε*M := by
    have p := h.nonneg
    unfold stepCost
    have aux := mul_le_mul_of_nonneg_left z hc.le
    have b : 0 ≤ C*C*(1+realCost C)*(L+ε*M) := by positivity
    have c : 0 ≤ C*(1+(C+1)*realCost C+C)*v.H - C*v.H := by
      linarith only [show 0 ≤ C*((C+1)*realCost C+C)*v.H by positivity]
    linarith only [h.full,aux,b,c,mul_nonneg hc.le p,mul_nonneg hc.le hl,
      mul_nonneg hc.le (mul_nonneg he hm)]
  have t : M ≤ stepCost C * (L+a^2*N) + stepCost C*ε*M := by
    unfold stepCost
    linarith only [h.full,mul_le_mul_of_nonneg_left g.lift hc.le,
      mul_le_mul_of_nonneg_left z (show 0 ≤ C*(C+1) by positivity),
      mul_nonneg hc.le hl,show 0 ≤ C*(1+C)*ε*M by positivity,
      show 0 ≤ C*(2+(C+1)*realCost C)*(a^2*N) by positivity]
  constructor
  · exact (absorb hm tiny r).trans_eq (by ring)
  · exact (absorb hm tiny t).trans_eq (by ring)

end Level
end
end QS.CoreZero.Orbit
