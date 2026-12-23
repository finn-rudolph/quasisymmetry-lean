module

public import QS.Proofs.PlaceAffineLinear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The Q₁ equation in the scaled linear case contains the extra factor t−2.
At t = 2 use C₁ to recover the same quadratic, with only units left. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Linear

open Cert Rows Face Formula

noncomputable section

/-- 10U² + (5(i+t)² − 60i − 10t − 10911)U − 10i² + 10t² − 2732t + 5424. -/
def quadratic :=
  let i := x 0
  let t := x 1
  let u := x 2
  let b := add (mul (c 5) (mul (add i t) (add i t)))
    (add (mul (c (-60)) i) (add (mul (c (-10)) t) (c (-10911))))
  let d := add (mul (c (-10)) (mul i i)) (add (mul (c 10) (mul t t))
    (add (mul (c (-2732)) t) (c 5424)))
  add (mul (c 10) (mul u u)) (add (mul b u) d)

def factorQ := add (c 2) (mul (c (-1)) (x 1))
def factorC := add (c 1) (mul (c (-4)) (x 2))

def atTwo (p : Poly) := p.insert 1 (Poly.num 1) (Poly.num 2)
def firstQ := restore (base (scaled true rowQ (-2)))
def firstC := ((atTwo (restore (profiles (base (scaled true rowC (-2)))))).strip 2).primitive

theorem q_check : firstQ.same ((Poly.ofF factorQ).mul (Poly.ofF quadratic)) = true := by
  decide +kernel

theorem c_check : firstC.same (((Poly.ofF factorC).pow 2).mul
    (atTwo (Poly.ofF quadratic)).neg) = true := by
  decide +kernel

theorem Normal.quadratic_zero {u : ℕ → ℂ} (n : Normal u) (s : Scaled true u) :
    (Poly.ofF quadratic).Represents u 0 := by
  have hq := (n.restore (n.base (s.q (-2)))).eq
    ((Poly.ofF_rep u factorQ).mul (Poly.ofF_rep u quadratic)) q_check
  have hz : quadratic.val u = 0 := by
    rcases mul_eq_zero.mp hq.symm with hf | h
    · have ht : u 1 = 2 := by norm_num [factorQ, val] at hf; linear_combination -hf
      have hs : factorC.val u = u 3 := by
        have h := n.s
        norm_num [factorC, sValue, val, ht] at h ⊢
        linear_combination -h
      have hc := n.restore (n.profiles s (n.base (s.c (-2))))
      have he := hc.insert 1 (Poly.num_rep _ 1) (Poly.num_rep _ 2) (by norm_num; exact ht)
      have hp : (atTwo (Poly.ofF quadratic)).Represents u (quadratic.val u) := by
        have hh := (Poly.ofF_rep u quadratic).replace 1 1 ((Poly.ofF quadratic).bound 1)
          (Poly.num_rep _ 1) (Poly.num_rep _ 2) (by norm_num; exact ht)
        simpa only [atTwo, Poly.insert, Int.cast_one, one_pow, one_mul] using hh
      have ha := ((he.strip 2 n.un).primitive).eq
        (((Poly.ofF_rep _ factorC).pow 2).mul hp.neg) c_check
      rw [hs] at ha
      exact neg_eq_zero.mp ((mul_eq_zero.mp ha.symm).resolve_left (pow_ne_zero _ n.sn))
    exact h
  exact hz ▸ Poly.ofF_rep u quadratic

def four := [Poly.ofF quadratic, finalRow rowC 2, finalRow rowM 0, finalRow rowM (-2)]

theorem vanish {u : ℕ → ℂ} (n : Normal u) (s : Scaled true u) :
    ∀ p ∈ four, p.Represents u 0 := by
  simp only [four, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl | rfl)
  · exact n.quadratic_zero s
  · exact n.finalRow s (s.c 2)
  · exact n.finalRow s (s.mrow 0)
  exact n.finalRow s (s.mrow (-2))

end

end QS.PressurePlace.Affine.Linear
