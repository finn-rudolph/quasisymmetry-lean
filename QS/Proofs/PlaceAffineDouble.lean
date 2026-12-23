module

public import QS.Proofs.PlaceAffineParams

/-! The affine test at b = 2. Eliminate E, B, c₃₀, c₁₂, F₄, H in order.
The cleared Q coefficient at −2 then eliminates n². No pivot has
to be inverted. The three polynomials use i = I₂/n, u = t₀/n. -/

@[expose] public section

namespace QS.PressurePlace.Affine.Double

open Cert Rows Face

noncomputable section

def base (a b : ℤ) (p : Poly) :=
  (((p.insert 7 (Poly.num 1) (Poly.var 4)).insert 5 (Poly.num b) (Poly.num a)).strip 4).primitive

def useE (a b : ℤ) (p : Poly) :=
  ((base a b p).solve 9 (base a b (scaled false rowQ 2))).primitive

def useB (a b : ℤ) (p : Poly) :=
  ((useE a b p).solve 10 (useE a b (scaled false rowQ 0))).primitive

def use30 (a b : ℤ) (p : Poly) :=
  ((useB a b p).solve 11 (useB a b (scaled false rowM 4))).primitive

def use12 (a b : ℤ) (p : Poly) :=
  ((use30 a b p).solve 12 (use30 a b (scaled false rowC 4))).primitive

def useF (a b : ℤ) (p : Poly) :=
  ((use12 a b p).solve 14 (use12 a b (scaled false rowC 0))).primitive

def useH (a b : ℤ) (p : Poly) :=
  (((useF a b p).solve 13 (useF a b (scaled false rowM 2))).strip 4).primitive

def finalRow (a b : ℤ) (r : CPoly) (d : ℤ) :=
  ((useH a b (scaled false r d)).solveSq 4 (base a b (scaled false rowQ (-2)))).primitive

def three (a b : ℤ) :=
  [finalRow a b rowC 2, finalRow a b rowM (-2), finalRow a b rowM 0]

theorem vanish {a b : ℤ} {u : ℕ → ℂ} (s : Scaled false u)
    (hn : u 4 ≠ 0) (hl : u 7 = u 4) (hy : (b : ℂ) * u 5 = a) :
    ∀ p ∈ three a b, p.Represents u 0 := by
  have h₀ {p : Poly} (h : p.Represents u 0) : (base a b p).Represents u 0 :=
    ((((h.insert 7 (Poly.num_rep _ 1) (Poly.var_rep _ 4) (by simpa using hl)).insert 5
      (Poly.num_rep _ b) (Poly.num_rep _ a) hy).strip 4 hn).primitive)
  have he {p : Poly} (h : p.Represents u 0) : (useE a b p).Represents u 0 :=
    ((h₀ h).solve 9 (h₀ (s.q 2))).primitive
  have hb {p : Poly} (h : p.Represents u 0) : (useB a b p).Represents u 0 :=
    ((he h).solve 10 (he (s.q 0))).primitive
  have hj {p : Poly} (h : p.Represents u 0) : (use30 a b p).Represents u 0 :=
    ((hb h).solve 11 (hb (s.mrow 4))).primitive
  have hc {p : Poly} (h : p.Represents u 0) : (use12 a b p).Represents u 0 :=
    ((hj h).solve 12 (hj (s.c 4))).primitive
  have hf {p : Poly} (h : p.Represents u 0) : (useF a b p).Represents u 0 :=
    ((hc h).solve 14 (hc (s.c 0))).primitive
  have hh {p : Poly} (h : p.Represents u 0) : (useH a b p).Represents u 0 :=
    (((hf h).solve 13 (hf (s.mrow 2))).strip 4 hn).primitive
  have hfin {r d} (h : (scaled false r d).Represents u 0) :
      (finalRow a b r d).Represents u 0 :=
    ((hh h).solveSq 4 (h₀ (s.q (-2)))).primitive
  simp only [three, List.mem_cons, List.not_mem_nil, or_false]
  rintro p (rfl | rfl | rfl)
  · exact hfin (s.c 2)
  · exact hfin (s.mrow (-2))
  exact hfin (s.mrow 0)

end

end QS.PressurePlace.Affine.Double
