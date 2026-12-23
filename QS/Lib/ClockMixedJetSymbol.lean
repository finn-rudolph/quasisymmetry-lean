module

public import QS.Lib.ClockMixedJetMatch
import Mathlib.Tactic.Ring

/-! Indicial response of Q and C, calculated from the normalized
packed rows. As in Slice.Pair, keep the constant and the change
at order m. A factor from loss of weight has both entries zero.
Slots 5,6,12,13,14 in the answer stand for changes, whereas the
profile slots and g stand for their constant values. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Mixed.Jet

open Polynomial (C X)

noncomputable section

open ActiveClock Slice Packed RowLift

namespace Symbol

def src (i : ℕ) : Pair :=
  if i < 4 then Pair.numP 1 else if i = 4 then Pair.numP (-1) else
  if i = 5 ∨ i = 6 then ⟨Pair.zeroP,v i⟩ else
  if 12 ≤ i ∧ i ≤ 14 then ⟨const 1,v i⟩ else
  if i = 39 then Pair.zero else
  if 25 ≤ i ∧ i < 64 then ⟨v i,Pair.zeroP⟩ else ⟨v (2*i+64),v (2*i+65)⟩

def mon : List ℕ → Pair
  | [] => Pair.numP 1
  | i::l => (src i).mul (mon l)

def compute : List Term → Pair
  | [] => Pair.zero
  | a::l => ((Pair.numP a.1).mul (mon a.2)).add (compute l)

def verify (l : List Term) (f : Form) :=
  (compute l).ok && Packed.check (compute l).lo (Lift.asPacked f)

open Form in
def Q : Form :=
  .plus (.times (.v 41) (sum [prod [.num (-2),.v 6],prod [.num (-6),.v 5]]))
    (.times (sq (.v 41)) (sum [prod [.num (-8),.v 14],prod [.num (-20),.v 13],
      prod [.num 12,.v 5],prod [.num (-8),.v 12]]))

open Form in
def C₃ : Form :=
  .plus (.times (sq (.v 41)) (sum [prod [.num (-48),.v 6],prod [.num 6,.v 14],
    prod [.num (-6),.v 13],prod [.num 108,.v 25,.v 12],prod [.num (-108),.v 27,.v 12],
    prod [.num (-144),.v 5],prod [.num (-54),.v 12]]))
    (.times (cube (.v 41)) (sum [prod [.num (-96),.v 14],prod [.num (-396),.v 13],
      prod [.num 144,.v 5],prod [.num (-480),.v 12]]))

theorem q : verify (codes 2 jet_Q2_0) Q = true := by decide +kernel
theorem c : verify (codes 3 jet_C_0) C₃ = true := by decide +kernel

/-- Semantics of a checked pair on a polynomial background. -/
def Tracks (m : ℕ) (u : ℕ → ℂ) (z : Pair) (x y : Polynomial ℂ) :=
  z.ok = true → Change m x y (val u z.hi) (val u z.lo)

namespace Tracks

variable {m : ℕ} {u : ℕ → ℂ} {p q : Pair} {x y r s : Polynomial ℂ}

theorem numP (hm : 0 < m) (u : ℕ → ℂ) (a : ℤ) :
    Tracks m u (Pair.numP a) a a := by
  intro _
  change Change m _ _ (val u (const a)) (val u Pair.zeroP)
  rw [num u a rfl,Pair.val_zero]
  simpa only [map_intCast] using Change.number hm a

theorem nil (hm : 0 < m) (u : ℕ → ℂ) : Tracks m u Pair.zero 0 0 := by
  intro _
  change Change m _ _ (val u Pair.zeroP) (val u Pair.zeroP)
  rw [Pair.val_zero]
  simpa only [map_zero] using Change.number hm 0

theorem add (hp : Tracks m u p x y) (hq : Tracks m u q r s) :
    Tracks m u (p.add q) (x+r) (y+s) := by
  intro h
  change (p.hi.ok && q.hi.ok && (p.lo.ok && q.lo.ok)) = true at h
  simp only [Bool.and_eq_true] at h
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.1,h.2.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h.1.2,h.2.2⟩
  simp only [Pair.add,val,Packed.plus,Cert.eval_addP]
  exact (hp h₁).add (hq h₂)

theorem mul (hp : Tracks m u p x y) (hq : Tracks m u q r s) :
    Tracks m u (p.mul q) (x*r) (y*s) := by
  intro h
  have h' := h
  simp only [Pair.ok,Pair.mul,Packed.plus,times,Bool.and_eq_true] at h'
  have h₁ : p.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.1,h'.2.2.1.1⟩
  have h₂ : q.ok = true := Bool.and_eq_true_iff.mpr ⟨h'.1.1.2,h'.2.1.1.2⟩
  have hv (q : Packed) : Gives u q (val u q) := fun _ => rfl
  have H := Bool.and_eq_true_iff.mp h
  change Change m _ _ (val u (times p.hi q.hi))
    (val u (Packed.plus (times p.hi q.lo) (times p.lo q.hi)))
  rw [((hv p.hi).mul (hv q.hi)) H.1,
    (((hv p.hi).mul (hv q.lo)).add ((hv p.lo).mul (hv q.hi))) H.2]
  exact (hp h₁).mul (hq h₂)

variable {v w : ℕ → Polynomial ℂ} (hm : 0 < m)
  (hs : ∀ i, Tracks m u (src i) (v i) (w i))
include hm hs

theorem product (l : List ℕ) : Tracks m u (mon l) (l.map v).prod (l.map w).prod := by
  induction l with
  | nil => simpa only [Int.cast_one,mon,List.map_nil,List.prod_nil] using numP hm u 1
  | cons i l ih =>
    rw [mon,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact (hs i).mul ih

theorem row (l : List Term) : Tracks m u (compute l) (readRow v l) (readRow w l) := by
  induction l with
  | nil => exact nil hm u
  | cons a l ih =>
    unfold readRow at *
    rw [compute,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact ((numP hm u a.1).mul (product hm hs a.2)).add ih

theorem checked {l : List Term} {f : Form} (hh : verify l f = true) :
    (readRow v l).coeff m - (readRow w l).coeff m = f.val u := by
  obtain ⟨ho,hc⟩ := Bool.and_eq_true_iff.mp hh
  exact (row hm hs l ho).diff.trans ((show Gives u (compute l).lo
    (val u (compute l).lo) from fun _ => rfl).checked (Lift.embed u f) hc)

end Tracks
end Symbol

end
end QS.ClockCurve.Curve.Mixed.Jet
