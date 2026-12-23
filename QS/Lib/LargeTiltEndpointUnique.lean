module

public import QS.Lib.AlgLargeTiltEdge
public import QS.Lib.LargeTiltSeriesUnique
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Comparison at the second point of H2, where dY = −12. In the signed
coordinates U = u, V = jv the rates of U+V and U−V are 2 and 6.
The angular rate 3 and the pressure variable of rate 6 account for the
other two free coefficients. All rates refer to the Euler field −2δ.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open PowerSeries Series

noncomputable section

/-- T denotes the coefficient of U−V. -/
structure Seed (K : Type) where
  j : K
  d : K
  Y : K
  h : K
  A : K
  B : K
  T : K
  W : K

variable {K : Type} [Field K]

def Seed.base (r : Seed K) : Axis → K
  | .a => -1
  | .b | .s => -r.j
  | .y => r.Y
  | .d => r.d
  | .h => r.h
  | _ => 0

structure Valid (r : Seed K) : Prop where
  sign : r.j^2 = -1
  profile : r.d*r.Y = -12

structure Matches (r : Seed K) (z : Axis → PowerSeries K) : Prop where
  center : ∀ i, constantCoeff (z i) = r.base i
  plus : coeff 2 (z .u) + r.j*coeff 2 (z .v) = 2*r.A
  angle : -r.j*coeff 3 (z .s) = r.B
  minus : coeff 6 (z .u) - r.j*coeff 6 (z .v) = r.T
  pressure : coeff 6 (z .w) = r.W

variable {r : Seed K} {z t : Axis → PowerSeries K} {n : ℕ}

theorem Valid.ne (g : Valid r) : r.j ≠ 0 := by
  intro h
  have he := g.sign
  simp [h] at he

variable [CharZero K]

/-- At the first disagreement the nonlinear terms cancel. The radial
determinant has roots −3,−4 and the angular determinant has roots 0,3. -/
theorem solve (g : Valid r) (hn : 0 < n) (e : Axis → K)
    (f : ∀ i, (mass i : K)*n*e i = -2*(Form.rhs i).lin r.base e)
    (p : n = 2 → e .u + r.j*e .v = 0)
    (s : n = 3 → e .s = 0)
    (m : n = 6 → e .u - r.j*e .v = 0)
    (w : n = 6 → e .w = 0) : ∀ i, e i = 0 := by
  have hu := f .u
  have hv := f .v
  have ha := f .a
  have hb := f .b
  have hs := f .s
  have hy := f .y
  have hw := f .w
  have hd := f .d
  have hh := f .h
  simp only [mass, Form.rhs, Form.spin, Form.radial, Form.lin, Form.val, Seed.base,
    Nat.cast_one, Nat.cast_ofNat, zero_mul, mul_zero, zero_add, add_zero, zero_sub, sub_zero,
    one_mul, neg_zero] at hu hv ha hb hs hy hw hd hh
  have nz : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have ed : e .d = 0 := (mul_eq_zero.mp hd).resolve_left nz
  have eh : e .h = 0 := (mul_eq_zero.mp hh).resolve_left nz
  have ep : e .u + r.j*e .v = 0 := by
    by_cases h : n = 2
    · exact p h
    apply mul_left_cancel₀ (show (n:K)-2 ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast h))
    linear_combination hu + r.j*hv + 2*e .u*g.sign
  have em : e .u - r.j*e .v = 0 := by
    by_cases h : n = 6
    · exact m h
    apply mul_left_cancel₀ (show (n:K)-6 ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast h))
    linear_combination hu - r.j*hv - 2*e .u*g.sign
  have eu : e .u = 0 := by linear_combination (ep + em)/2
  have ev : e .v = 0 := by
    apply mul_left_cancel₀ g.ne
    linear_combination (ep - em)/2
  have ew : e .w = 0 := by
    by_cases h : n = 6
    · exact w h
    apply mul_left_cancel₀ (show (n:K)-6 ≠ 0 from sub_ne_zero.mpr (by exact_mod_cast h))
    linear_combination hw
  simp only [eu, ev, ed, zero_mul, mul_zero, add_zero, sub_zero] at ha hy
  have ea : e .a = 0 := by
    have h₃ : (n:K)+3 ≠ 0 := by exact_mod_cast (show n+3 ≠ 0 by omega)
    have h₄ : (n:K)+4 ≠ 0 := by exact_mod_cast (show n+4 ≠ 0 by omega)
    apply mul_left_cancel₀ (mul_ne_zero h₃ h₄)
    linear_combination (n:K)*ha/8 + r.d*hy/4 + e .a*g.profile
  have ey : e .y = 0 := by
    apply mul_left_cancel₀ nz
    linear_combination hy + 4*r.Y*ea
  simp only [eu, ev, ed, ea, ey, zero_mul, mul_zero, zero_add, add_zero, sub_zero, neg_zero,
    zero_pow (by decide : 2 ≠ 0), Nat.reduceSub, pow_one] at hs
  have eb : e .b = 0 := by
    by_cases h : n = 3
    · rw [s h, h] at hb
      push_cast at hb
      linear_combination hb
    apply mul_left_cancel₀ (mul_ne_zero nz (show (n:K)-3 ≠ 0 from
      sub_ne_zero.mpr (by exact_mod_cast h)))
    linear_combination ((n:K)-1)*hb - hs/16 + e .b*g.profile
  have es : e .s = 0 := by rw [eb] at hb; linear_combination hb/2
  intro i
  cases i <;> assumption

theorem unique (g : Valid r) (a : Matches r z) (b : Matches r t)
    (fz : ∀ i ≤ n, Flow z i) (ft : ∀ i ≤ n, Flow t i) :
    ∀ k, coeff n (z k) = coeff n (t k) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      intro i
      rw [coeff_zero_eq_constantCoeff, a.center, b.center]
    have low : ∀ i < n, ∀ k, coeff i (z k) = coeff i (t k) :=
      fun i hi => ih i hi (fun j hj => fz j (hj.trans hi.le)) (fun j hj => ft j (hj.trans hi.le))
    let e := fun k => coeff n (z k - t k)
    have hc : ∀ i, Contact n (z i) (t i) (r.base i) (e i) :=
      fun i => ⟨a.center i, b.center i, fun j hj => low j hj i, rfl⟩
    intro k
    rw [← sub_eq_zero, ← map_sub]
    apply solve g (Nat.pos_of_ne_zero hn) e _ _ _ _ _ k
    · intro i
      rw [← (Form.contact hc (Form.rhs i)).top]
      simp only [e, map_sub, mul_sub, fz n le_rfl i, ft n le_rfl i]
    · intro h
      simp only [e,h,map_sub]
      linear_combination a.plus - b.plus
    · intro h
      simp only [e,h,map_sub]
      apply mul_left_cancel₀ g.ne
      linear_combination b.angle - a.angle
    · intro h
      simp only [e,h,map_sub]
      linear_combination a.minus - b.minus
    · intro h
      simp only [e,h,map_sub,a.pressure,b.pressure,sub_self]

theorem pressure_eq (g : Valid r) (a : Matches r z) (b : Matches r t)
    (fz : ∀ i ≤ n, Flow z i) (ft : ∀ i ≤ n, Flow t i) (row : Form.residual.val z = 0) :
    coeff n (Form.residual.val t) = 0 := by
  have hc : ∀ i, Contact (n+1) (z i) (t i) (r.base i) (coeff (n+1) (z i - t i)) :=
    fun i => ⟨a.center i, b.center i, fun k hk =>
      unique g a b (fun j hj => fz j (hj.trans (Nat.le_of_lt_succ hk)))
        (fun j hj => ft j (hj.trans (Nat.le_of_lt_succ hk))) i, rfl⟩
  rw [← (Form.contact hc Form.residual).low n (Nat.lt_succ_self _), row, map_zero]

/-- The factorization of the norm over K gives the pole guard without
a separate expansion of its coefficient in degree eight. -/
theorem pole (g : Valid r) (a : Matches r z)
    (p : z .w = 0 ∨ z .y = 0 ∨ z .u^2 + z .v^2 = 0) :
    r.A = 0 ∨ r.T = 0 ∨ r.W = 0 := by
  rcases p with hw | hy | hn
  · exact .inr (.inr (by rw [← a.pressure,hw,map_zero]))
  · have ey := a.center .y
    rw [hy, map_zero, Seed.base] at ey
    have h := g.profile
    simp [← ey] at h
  have hj : (C r.j)^2 = -1 := by rw [← map_pow,g.sign,map_neg,map_one]
  have h : (z .u+C r.j*z .v)*(z .u-C r.j*z .v) = 0 := by
    linear_combination hn - (z .v)^2*hj
  rcases mul_eq_zero.mp h with h | h
  · have he := congrArg (coeff 2) h
    rw [map_add, coeff_C_mul, a.plus, map_zero] at he
    exact .inl ((mul_eq_zero.mp he).resolve_left (by norm_num))
  have he := congrArg (coeff 6) h
  rw [map_sub, coeff_C_mul, a.minus, map_zero] at he
  exact .inr (.inl he)

end
end QS.LargeTilt.Endpoint
