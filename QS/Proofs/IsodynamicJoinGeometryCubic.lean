module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The cubic of `IsodynamicJoinGeometry`.

For `c(r) = r F₀ - A² - r (K - P r / 2)²` with `P ≠ 0`, `A ≠ 0`, and a point `x* > 0` with
`K - P x* / 2 = 0` and `c(x*) > 0`: three simple real roots `x₀ < 0 < a < x* = 2K/P < b`,
`a F₀ > A²`, `c ≥ 0` on positive reals exactly on `[a, b]`, and `A (2 K F₀ - A² P) ≠ 0`.
One-variable algebra only: the intermediate value theorem and a Vandermonde argument. -/

public section

namespace QS.IsodynamicJoin

/-- The derivative of the cubic, `c'(r) = F₀ - U² + r P U` with `U = K - P r / 2`. -/
theorem hasDerivAt_cubic (F₀ A K P r : ℝ) :
    HasDerivAt (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2)
      (F₀ - (K - P * r / 2) ^ 2 + r * P * (K - P * r / 2)) r := by
  have h := ((((hasDerivAt_pow 3 r).const_mul (-(P ^ 2 / 4))).add
    ((hasDerivAt_pow 2 r).const_mul (K * P))).add
    ((hasDerivAt_id r).const_mul (F₀ - K ^ 2))).sub_const (A ^ 2)
  convert h using 1
  · funext y; simp only [id, Pi.add_apply]; ring
  · push_cast; ring

/-- Sign of `-k (r - x₀)(r - a)(r - b)` to the right of `x₀`. -/
theorem nonneg_factor_iff {k x₀ a b r : ℝ} (hk : 0 < k) (h0 : x₀ < r) (hab : a < b) :
    0 ≤ -k * ((r - x₀) * (r - a) * (r - b)) ↔ a ≤ r ∧ r ≤ b := by
  have hr0 : 0 < r - x₀ := by linarith
  constructor
  · intro h
    by_contra hn
    have hpos : 0 < (r - a) * (r - b) := by
      rcases not_and_or.1 hn with h1 | h1
      · have h1 : r - a < 0 := by linarith [not_le.1 h1]
        exact mul_pos_of_neg_of_neg h1 (by linarith)
      · have h1 : 0 < r - b := by linarith [not_le.1 h1]
        exact mul_pos (by linarith) h1
    have h2 : 0 < (r - x₀) * ((r - a) * (r - b)) := mul_pos hr0 hpos
    have h3 : 0 < k * ((r - x₀) * (r - a) * (r - b)) := by
      rw [mul_assoc (r - x₀)]; exact mul_pos hk h2
    linarith
  · rintro ⟨h1, h2⟩
    have h3 : (r - a) * (r - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have h4 : (r - x₀) * ((r - a) * (r - b)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le h3
    have h5 : k * ((r - x₀) * (r - a) * (r - b)) ≤ 0 := by
      rw [mul_assoc (r - x₀)]; exact mul_nonpos_of_nonneg_of_nonpos hk.le h4
    linarith

theorem pos_factor {k x₀ a b r : ℝ} (hk : 0 < k) (h0 : x₀ < r) (h1 : a < r) (h2 : r < b) :
    0 < -k * ((r - x₀) * (r - a) * (r - b)) := by
  have h3 : (r - a) * (r - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have h4 : (r - x₀) * ((r - a) * (r - b)) < 0 := mul_neg_of_pos_of_neg (by linarith) h3
  have h5 : k * ((r - x₀) * (r - a) * (r - b)) < 0 := by
    rw [mul_assoc (r - x₀)]; exact mul_neg_of_pos_of_neg hk h4
  linarith

theorem deriv_cubic (F₀ A K P r : ℝ) :
    deriv (fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2) r =
      F₀ - (K - P * r / 2) ^ 2 + r * P * (K - P * r / 2) :=
  (hasDerivAt_cubic F₀ A K P r).deriv

/-- The cubic with three simple real roots around `x*`. -/
theorem cubic_roots {F₀ A K P xs : ℝ} (hP : P ≠ 0) (hA : A ≠ 0) (hF : 0 < F₀) (hxs : 0 < xs)
    (hK : K - P * xs / 2 = 0)
    (hpos : 0 < xs * F₀ - A ^ 2 - xs * (K - P * xs / 2) ^ 2) :
    let c := fun r : ℝ => r * F₀ - A ^ 2 - r * (K - P * r / 2) ^ 2
    ∃ x₀ a b : ℝ, x₀ < 0 ∧ 0 < a ∧ a < 2 * K / P ∧ 2 * K / P < b ∧ a * F₀ > A ^ 2 ∧
      (∀ r, c r = 0 ↔ r = x₀ ∨ r = a ∨ r = b) ∧ (∀ r, c r = 0 → deriv c r ≠ 0) ∧
      (∀ r, 0 < r → (0 ≤ c r ↔ a ≤ r ∧ r ≤ b)) ∧ (∀ r, a < r → r < b → 0 < c r) ∧
      A * (2 * K * F₀ - A ^ 2 * P) ≠ 0 ∧ 0 < deriv c a ∧ deriv c b < 0 := by
  intro c
  have hcont : Continuous c := by
    simp only [c]; fun_prop
  have hxsK : 2 * K / P = xs := by
    field_simp; linarith
  have hPa : 0 < |P| := abs_pos.mpr hP
  have hPsq : |P| ^ 2 = P ^ 2 := sq_abs P
  have hA2 : 0 < A ^ 2 := by positivity
  -- c(0) < 0
  have hc0 : c 0 < 0 := by simp only [c]; nlinarith
  -- a point to the right with c < 0
  set d := 2 * (F₀ + 1) / |P| with hd
  have hdpos : 0 < d := by positivity
  have hPd : |P| * d = 2 * (F₀ + 1) := by rw [hd]; field_simp
  have hcR : c (xs + d) < 0 := by
    have hU : K - P * (xs + d) / 2 = -(P * d / 2) := by linear_combination hK
    have hU2 : (K - P * (xs + d) / 2) ^ 2 = (F₀ + 1) ^ 2 := by
      rw [hU]
      have : (P * d) ^ 2 = (|P| * d) ^ 2 := by rw [mul_pow, mul_pow, hPsq]
      nlinarith [this, hPd]
    simp only [c]
    rw [hU2]
    have h1 : F₀ - (F₀ + 1) ^ 2 < 0 := by nlinarith
    have h2 : 0 < xs + d := by linarith
    nlinarith [mul_neg_of_pos_of_neg h2 h1]
  -- a point to the left with c > 0
  set m := max (A ^ 2 + 1) d with hm
  have hm1 : A ^ 2 + 1 ≤ m := le_max_left _ _
  have hm2 : d ≤ m := le_max_right _ _
  have hmpos : 0 < m := by linarith
  have hcL : 0 < c (-m) := by
    have hU : K - P * (-m) / 2 = P * (xs + m) / 2 := by linear_combination hK
    have hU2 : (F₀ + 1) ^ 2 ≤ (K - P * (-m) / 2) ^ 2 := by
      rw [hU]
      have h1 : 2 * (F₀ + 1) ≤ |P| * (xs + m) := by
        rw [← hPd]; apply mul_le_mul_of_nonneg_left _ hPa.le; linarith
      have h2 : (2 * (F₀ + 1)) ^ 2 ≤ (|P| * (xs + m)) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) h1
      have h3 : (|P| * (xs + m)) ^ 2 = (P * (xs + m)) ^ 2 := by rw [mul_pow, mul_pow, hPsq]
      nlinarith [h2, h3]
    simp only [c]
    have h4 : 1 ≤ (K - P * (-m) / 2) ^ 2 - F₀ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h4 hmpos.le]
  -- the three roots
  obtain ⟨x₀, ⟨hx₀1, hx₀2⟩, hcx₀⟩ :=
    intermediate_value_Ioo' (show -m ≤ 0 by linarith) hcont.continuousOn ⟨hc0, hcL⟩
  obtain ⟨a, ⟨ha1, ha2⟩, hca⟩ :=
    intermediate_value_Ioo hxs.le hcont.continuousOn ⟨hc0, by simpa [c] using hpos⟩
  obtain ⟨b, ⟨hb1, hb2⟩, hcb⟩ :=
    intermediate_value_Ioo' (show xs ≤ xs + d by linarith) hcont.continuousOn
      ⟨hcR, by simpa [c] using hpos⟩
  have hcx₀' : x₀ * F₀ - A ^ 2 - x₀ * (K - P * x₀ / 2) ^ 2 = 0 := hcx₀
  have hca' : a * F₀ - A ^ 2 - a * (K - P * a / 2) ^ 2 = 0 := hca
  have hcb' : b * F₀ - A ^ 2 - b * (K - P * b / 2) ^ 2 = 0 := hcb
  -- the factorization, by a Vandermonde argument on the quadratic remainder
  have hE : ∀ r, c r + P ^ 2 / 4 * ((r - x₀) * (r - a) * (r - b)) =
      (K * P - P ^ 2 / 4 * (x₀ + a + b)) * r ^ 2 +
        (F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b)) * r +
        (-A ^ 2 - P ^ 2 / 4 * (x₀ * a * b)) := by
    intro r; simp only [c]; ring
  generalize hα : K * P - P ^ 2 / 4 * (x₀ + a + b) = α at hE
  generalize hβ : F₀ - K ^ 2 + P ^ 2 / 4 * (x₀ * a + x₀ * b + a * b) = β at hE
  generalize hγ : -A ^ 2 - P ^ 2 / 4 * (x₀ * a * b) = γ at hE
  have e0 : α * x₀ ^ 2 + β * x₀ + γ = 0 := by
    rw [← hE, show c x₀ = 0 from hcx₀]; ring
  have ea : α * a ^ 2 + β * a + γ = 0 := by
    rw [← hE, show c a = 0 from hca]; ring
  have eb : α * b ^ 2 + β * b + γ = 0 := by
    rw [← hE, show c b = 0 from hcb]; ring
  have hx₀a : x₀ - a ≠ 0 := by linarith
  have hab : a - b ≠ 0 := by linarith
  have hx₀b : x₀ - b ≠ 0 := by linarith
  have l1 : α * (x₀ + a) + β = 0 := by
    have : (x₀ - a) * (α * (x₀ + a) + β) = 0 := by linear_combination e0 - ea
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx₀a
    · exact h
  have l2 : α * (a + b) + β = 0 := by
    have : (a - b) * (α * (a + b) + β) = 0 := by linear_combination ea - eb
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hab
    · exact h
  have hα0 : α = 0 := by
    have : (x₀ - b) * α = 0 := by linear_combination l1 - l2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hx₀b
    · exact h
  have hβ0 : β = 0 := by rw [hα0] at l1; linarith
  have hγ0 : γ = 0 := by rw [hα0, hβ0] at e0; linarith
  have hfac : ∀ r, c r = -(P ^ 2 / 4) * ((r - x₀) * (r - a) * (r - b)) := by
    intro r; have := hE r; rw [hα0, hβ0, hγ0] at this; linarith
  have hP2 : 0 < P ^ 2 / 4 := by positivity
  have hroots : ∀ r, c r = 0 ↔ r = x₀ ∨ r = a ∨ r = b := by
    intro r
    rw [hfac r]
    constructor
    · intro h
      have h' : (r - x₀) * (r - a) * (r - b) = 0 := by
        rcases mul_eq_zero.1 h with h1 | h1
        · exact absurd h1 (by linarith)
        · exact h1
      rcases mul_eq_zero.1 h' with h1 | h1
      · rcases mul_eq_zero.1 h1 with h2 | h2
        · left; linarith
        · right; left; linarith
      · right; right; linarith
    · rintro (h | h | h) <;> subst h <;> ring
  have hderiv : ∀ r, deriv c r =
      -(P ^ 2 / 4) * ((r - a) * (r - b) + (r - x₀) * (r - b) + (r - x₀) * (r - a)) := by
    intro r
    have hd : deriv c r = F₀ - (K - P * r / 2) ^ 2 + r * P * (K - P * r / 2) :=
      deriv_cubic F₀ A K P r
    rw [hd]
    rw [← hα] at hα0
    rw [← hβ] at hβ0
    linear_combination (2 * r) * hα0 + hβ0
  refine ⟨x₀, a, b, hx₀2, ha1, hxsK ▸ ha2, hxsK ▸ hb1, ?_, hroots, ?_, ?_, ?_, ?_⟩
  · -- a F₀ > A²
    have hUa : K - P * a / 2 ≠ 0 := by
      intro h
      have : P * (xs - a) = 0 := by linear_combination 2 * h - 2 * hK
      rcases mul_eq_zero.1 this with h' | h'
      · exact hP h'
      · linarith
    have : 0 < a * (K - P * a / 2) ^ 2 := by positivity
    linarith
  · intro r hr
    rw [hderiv r]
    have hP2' : -(P ^ 2 / 4) ≠ 0 := by linarith
    rcases (hroots r).1 hr with h | h | h <;> rw [h]
    · have : (x₀ - a) * (x₀ - b) ≠ 0 := mul_ne_zero hx₀a hx₀b
      refine mul_ne_zero hP2' ?_
      intro h'; apply this; linear_combination h'
    · have : (a - x₀) * (a - b) ≠ 0 := mul_ne_zero (by linarith) hab
      refine mul_ne_zero hP2' ?_
      intro h'; apply this; linear_combination h'
    · have : (b - x₀) * (b - a) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
      refine mul_ne_zero hP2' ?_
      intro h'; apply this; linear_combination h'
  · intro r hr
    rw [hfac r]
    exact nonneg_factor_iff hP2 (by linarith) (by linarith)
  · intro r h1 h2
    rw [hfac r]
    exact pos_factor hP2 (by linarith) h1 h2
  · refine ⟨?_, ?_, ?_⟩
    · have h1 : 2 * K * F₀ - A ^ 2 * P = P * (xs * F₀ - A ^ 2) := by
        linear_combination F₀ * hK * 2
      have h2 : 0 < xs * F₀ - A ^ 2 := by rw [hK] at hpos; linarith
      rw [h1]
      exact mul_ne_zero hA (mul_ne_zero hP h2.ne')
    · rw [hderiv a]
      have h1 : 0 < (a - x₀) * (b - a) := mul_pos (by linarith) (by linarith)
      have e : (a - a) * (a - b) + (a - x₀) * (a - b) + (a - x₀) * (a - a) =
          -((a - x₀) * (b - a)) := by ring
      rw [e, neg_mul_neg]
      exact mul_pos hP2 h1
    · rw [hderiv b]
      have h1 : 0 < (b - x₀) * (b - a) := mul_pos (by linarith) (by linarith)
      have e : (b - a) * (b - b) + (b - x₀) * (b - b) + (b - x₀) * (b - a) =
          (b - x₀) * (b - a) := by ring
      rw [e, neg_mul]
      exact neg_neg_of_pos (mul_pos hP2 h1)

/-- With `A = 0`, `q² = x (F₀ - U²)`, the derivative along `B` of
`z + ν q + μ q / x` is `-U + ν dq + μ (dq / x - 2q² / x²)`, and
`D P x · (that) = -2 P² U² x + (F₀ - U²)(4KP - 2PU - D) < 0`. -/
theorem j13_algebra {P K F₀ x U q dq ν μ : ℝ} (hP : P ≠ 0) (hx : 0 < x) (hF : 0 < F₀)
    (hU : U = K - P * x / 2) (hq : q ^ 2 = x * (F₀ - U ^ 2)) (hdq : dq = P * x * U + F₀ - U ^ 2)
    (hν : ν = P / (2 * K ^ 2 + 3 * P ^ 2 + F₀ + 1)) (hμ : μ = (1 - 2 * K * ν) / P)
    (h0 : -U + ν * dq + μ * (q * (-(x ^ 2)⁻¹ * (2 * q)) + x⁻¹ * dq) = 0) : False := by
  have hD : 0 < 2 * K ^ 2 + 3 * P ^ 2 + F₀ + 1 := by positivity
  set D := 2 * K ^ 2 + 3 * P ^ 2 + F₀ + 1 with hDdef
  have key : D * P * x * (-U + ν * dq + μ * (q * (-(x ^ 2)⁻¹ * (2 * q)) + x⁻¹ * dq)) =
      -2 * P ^ 2 * U ^ 2 * x + (F₀ - U ^ 2) * (4 * K * P - 2 * P * U - D) := by
    have hqq : q * (-(x ^ 2)⁻¹ * (2 * q)) = -(2 * q ^ 2) / x ^ 2 := by ring
    rw [hqq, hq, hμ, hν, hdq]
    have hDne : D ≠ 0 := hD.ne'
    have hxne : x ≠ 0 := hx.ne'
    rw [hU]
    field_simp
    ring
  rw [h0, mul_zero] at key
  have hFU : 0 ≤ F₀ - U ^ 2 := by
    have := sq_nonneg q
    rw [hq] at this
    exact (mul_nonneg_iff_of_pos_left hx).1 this
  have hneg : 4 * K * P - 2 * P * U - D < 0 := by
    rw [hDdef]; nlinarith [sq_nonneg (K - P), sq_nonneg (P + U)]
  have hP2 : 0 < P ^ 2 := by positivity
  have t1 : 0 ≤ P ^ 2 * U ^ 2 * x := by positivity
  have t2 : 0 ≤ (F₀ - U ^ 2) * -(4 * K * P - 2 * P * U - D) :=
    mul_nonneg hFU (neg_nonneg.2 hneg.le)
  have e1 : P ^ 2 * U ^ 2 * x = 0 := by linarith
  have e2 : (F₀ - U ^ 2) * -(4 * K * P - 2 * P * U - D) = 0 := by linarith
  have hU0 : U = 0 := by
    rcases mul_eq_zero.1 e1 with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hP2.ne'
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
    · exact absurd h1 hx.ne'
  rcases mul_eq_zero.1 e2 with h1 | h1
  · rw [hU0] at h1; linarith
  · linarith

end QS.IsodynamicJoin
