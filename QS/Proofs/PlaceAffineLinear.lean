module

public import QS.Proofs.PlaceAffineNormalize

/-! Scale by L2 and eliminate the profiles. In this calculation 2t
is replaced by 5−4U−S until the end. Thus every factor dropped is
an integer or a power of one of the three known units ℓ, U, S. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Linear

open Cert Rows Face

noncomputable section

def clean (p : Poly) := (((p.strip 4).strip 2).strip 3).primitive

def base (p : Poly) :=
  let q := p.insert 7 (Poly.num 1) (Poly.ofF nValue)
  let r := (q.insert 5 (Poly.num 583) (Poly.num 5)).insert 6 (Poly.num 5) (Poly.num 583)
  let t := r.replace 4 4 (r.bound 4 / 4) (Poly.ofF left4) (Poly.ofF right4)
  clean (t.insert 1 (Poly.num 2) (Poly.ofF tValue))

def use30 (p : Poly) := clean ((base p).solve 11 (base (scaled true rowM 4)))
def use12 (p : Poly) := clean ((use30 p).solve 12 (use30 (scaled true rowC 4)))
def useF (p : Poly) := clean ((use12 p).solve 14 (use12 (scaled true rowC 0)))

def profiles (p : Poly) :=
  let r := clean (p.solve 10 (base (scaled true rowQ 0)))
  clean (r.solve 9 (base (scaled true rowQ 2)))

def restore (p : Poly) := (p.insert 3 (Poly.num 1) (Poly.ofF sValue)).primitive

def finalRow (r : CPoly) (d : ℤ) := restore (profiles (useF (scaled true r d)))

variable {u : ℕ → ℂ} {p : Poly}

theorem Normal.clean (n : Normal u) (hp : p.Represents u 0) : (clean p).Represents u 0 :=
  (((hp.strip 4 n.ln).strip 2 n.un).strip 3 n.sn).primitive

theorem Normal.base (n : Normal u) (hp : p.Represents u 0) : (base p).Represents u 0 := by
  have hq := hp.insert 7 (Poly.num_rep _ 1) (Poly.ofF_rep _ nValue)
    (by rw [Int.cast_one, one_mul]; exact n.n)
  have hy := hq.insert 5 (Poly.num_rep _ 583) (Poly.num_rep _ 5)
    (by norm_num; exact n.y)
  have hr := hy.insert 6 (Poly.num_rep _ 5) (Poly.num_rep _ 583)
    (by norm_num; exact n.yi)
  exact n.clean ((hr.elim 4 4 _ (Poly.ofF_rep _ left4) (Poly.ofF_rep _ right4) n.fourth).insert 1
    (Poly.num_rep _ 2) (Poly.ofF_rep _ tValue) (by norm_num; exact n.t))

theorem Normal.profiles (n : Normal u) (s : Scaled true u) (hp : p.Represents u 0) :
    (profiles p).Represents u 0 :=
  n.clean ((n.clean (hp.solve 10 (n.base (s.q 0)))).solve 9 (n.base (s.q 2)))

theorem Normal.restore (n : Normal u) (hp : p.Represents u 0) : (restore p).Represents u 0 :=
  (hp.insert 3 (Poly.num_rep _ 1) (Poly.ofF_rep _ sValue)
    (by rw [Int.cast_one, one_mul]; exact n.s)).primitive

/-- In L2 the coefficients C₋₁, M₀, M₁ have k-degrees 2, 0, −2.
After using M₋₂ their dependence on c₁₂ and H has rank one.
Eliminating c₁₂ therefore removes H too. -/
theorem Normal.finalRow (n : Normal u) (s : Scaled true u) {r d}
    (hp : (scaled true r d).Represents u 0) : (finalRow r d).Represents u 0 := by
  have hj {p : Poly} (h : p.Represents u 0) : (use30 p).Represents u 0 :=
    n.clean ((n.base h).solve 11 (n.base (s.mrow 4)))
  have hc {p : Poly} (h : p.Represents u 0) : (use12 p).Represents u 0 :=
    n.clean ((hj h).solve 12 (hj (s.c 4)))
  have hf : (useF (scaled true r d)).Represents u 0 :=
    n.clean ((hc hp).solve 14 (hc (s.c 0)))
  exact n.restore (n.profiles s hf)

end

end QS.PressurePlace.Affine.Linear
