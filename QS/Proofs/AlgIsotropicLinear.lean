module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Tangent and resonance tests at x=-2 on the signed section.
The pressure row removes the irrational rates. For uniqueness at integer
orders it suffices to use the four by four block of the field alone. -/

@[expose] public section

namespace QS.Isotropic

open ParticularAlg.Fast.Branch.Signed.StarSeries PressurePlace SeriesJet

noncomputable section

variable {K : Type} [Field K]

def origin (d h : K) := args (-2) 1 1 3 (-6) 0 d h

/-- Linearized equations when t and Y do not vary. -/
structure Block (r X A B S : K) : Prop where
  x : r*X = -2*X+2*A-2*B
  a : r*A = X-2*A+B
  b : r*B = -3*A+5*B+S
  s : r*S = 10*X+29*A+B+3*S

theorem linear_field (d h : K) (v : ℕ → K) (i : ℕ) (hi : i < 6) :
    variation (origin d h) v (velocity i) =
    args (32*(-2*v 0-6*v 1+2*v 2-2*v 3)) (192*v 1)
      (32*(v 0+3*v 1-2*v 2+v 3-v 5)-16*d*v 5) (32*(-3*v 2+9*v 1+5*v 3+v 4))
      (32*(10*v 0-21*v 1+29*v 2+v 3+3*v 4+(2*d+5)*v 5)) (128*v 5) 0 0 i := by
  interval_cases i <;>
    simp only [velocity,variation,Formula.val,origin,args,spin,sc,zero_mul,mul_zero,
      add_zero,zero_add] <;> push_cast <;> ring

theorem linear_pressure (d h : K) (v : ℕ → K) (ht : v 1 = 0) (hy : v 5 = 0) :
    variation (origin d h) v rForm = -192*(47*v 0+26*v 2+13*v 3-2*v 4) := by
  simp only [rForm,variation,Formula.val,origin,args,ht,hy,zero_mul,mul_zero,
    add_zero,zero_add]
  push_cast
  ring

variable [CharZero K] {r X A B S : K}

theorem block (d h : K) (v : ℕ → K) (hr : ∀ i, i < 6 →
    variation (origin d h) v (velocity i) = 32*r*v i)
    (ht : v 1 = 0) (hy : v 5 = 0) : Block r (v 0) (v 2) (v 3) (v 4) := by
  have E (i : ℕ) (hi : i < 6) := (linear_field d h v i hi).symm.trans (hr _ hi)
  have x := E 0 (by decide)
  have a := E 2 (by decide)
  have b := E 3 (by decide)
  have s := E 4 (by decide)
  simp only [args,ht,hy] at x a b s
  constructor
  · linear_combination -x/32
  · linear_combination -a/32
  · linear_combination -b/32
  · linear_combination -s/32

theorem Block.kill (v : Block r X A B S) (hx : X = 0) (hr : r+1 ≠ 0) :
    X = 0 ∧ A = 0 ∧ B = 0 ∧ S = 0 := by
  have ha : A = 0 := by
    apply mul_left_cancel₀ hr
    linear_combination v.a + v.x/2 - r*hx/2
  have hb : B = 0 := by linear_combination v.x/2 - (r/2+1)*hx + ha
  exact ⟨hx,ha,hb,by linear_combination -v.b + 3*ha + (r-5)*hb⟩

theorem Block.natural {n : ℕ} (v : Block (n:K) X A B S) :
    X = 0 ∧ A = 0 ∧ B = 0 ∧ S = 0 := by
  have nc : (n:K)^3-6*n^2-n+24 ≠ 0 := by
    suffices (n:ℤ)^3-6*n^2-n+24 ≠ 0 by exact_mod_cast this
    rcases lt_or_ge n 7 with h|h
    · interval_cases n <;> norm_num
    have e : (0:ℤ) < (n:ℤ)^3-6*n^2-n+24 := by
      have hh : (7:ℤ) ≤ n := by exact_mod_cast h
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg (n:ℤ))]
    exact e.ne'
  have hn : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  apply v.kill _ (by exact_mod_cast (show n+1 ≠ 0 by omega))
  apply mul_left_cancel₀ (mul_ne_zero hn nc)
  linear_combination ((n:K)^3-6*n^2+n-10)*v.x + 2*((n:K)-8)*(n+3:K)*v.a -
    2*((n:K)-3)*(n+1:K)*v.b - 2*(n+1:K)*v.s

/-- Three derivatives suffice to leave only the tangent of H1, of rate −2. -/
theorem Block.observed (v : Block r X A B S) (hr : r+2 ≠ 0) (h₁ : r+1 ≠ 0)
    (e : 47*X+26*A+13*B-2*S = 0) :
    X = 0 ∧ A = 0 ∧ B = 0 ∧ S = 0 := by
  have f : -88*X-55*A-5*B+7*S = 0 := by
    linear_combination r*e - 47*v.x - 26*v.a - 13*v.b + 2*v.s
  have g : 191*X+152*A+103*B+16*S = 0 := by
    linear_combination r*f + 88*v.x + 55*v.a + 5*v.b - 7*v.s
  have y : A-B = 0 := by linear_combination (-305*e-126*f+17*g)/1584
  apply v.kill _ h₁
  apply mul_left_cancel₀ hr
  linear_combination v.x + 2*y

end
end QS.Isotropic
