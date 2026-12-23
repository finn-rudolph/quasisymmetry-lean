module

public import QS.Lib.HorizonVelocityFlow
public import QS.Lib.IndependentClockDimensionShellChecks
import Mathlib.Tactic.Ring

/-! Regularity of the scaled terms outside the principal part.
After lowering the guard, each copy of Z and each pair of unused
tilt factors absorb two powers of k. The kernel checks the budget
directly on both packed polar rows. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Velocity

open ActiveClock Cert Shell

noncomputable section

def budget (p : Packed) (d : ℕ) := p.terms.all fun s =>
  Nat.ble (digit s.2 0) (2*digit s.2 43 + digit s.2 1 + 2*((d-wt s.2)/2))

theorem radial_budget : budget (lower Polar.L 1) 2 = true := by decide +kernel
theorem angular_budget : budget (lower Polar.B 2) 3 = true := by decide +kernel

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K} {R : Subring K}

/-- With i = k⁻¹, z = 1/(24 norm), t = c, the two paired factors on
the right become y/24 and yG. Both are in the normal ideal. -/
private theorem balance {k i : K} (h : k*i = 1) (z t : K) {e p r j : ℕ}
    (hp : p ≤ 2*j+r+2*(e/2)) :
    t^e*(k^p*i^r*z^j) =
      (k^2*z)^j*(k^2*t^2)^(e/2)*t^(e%2)*i^(2*j+r+2*(e/2)-p) := by
  have he : k^p*i^r = k^(2*j+2*(e/2))*i^(2*j+r+2*(e/2)-p) := by
    apply mul_left_cancel₀ (pow_ne_zero p (right_ne_zero_of_mul (h.symm ▸ one_ne_zero)))
    rw [← mul_assoc,← mul_pow,mul_comm i k,h,one_pow,one_mul,
      mul_left_comm (i^p),← pow_add,
      show p+(2*j+r+2*(e/2)-p) = 2*j+2*(e/2)+r by omega,
      pow_add i,← mul_assoc,← mul_pow,h,one_pow,one_mul]
  rw [he,show t^e = (t^2)^(e/2)*t^(e%2) by rw [← pow_mul,← pow_add]; congr 1; omega,
    pow_add k,pow_mul k,pow_mul k,mul_pow,mul_pow]
  ring

/-- Strip off the three factors accounted for by the budget. -/
private def rest (x : ℕ → K) (i : ℕ) :=
  if i = 0 ∨ i = 1 ∨ i = 43 then 1 else point (c x) x i

private theorem split_mono (x : ℕ → K) (m : ℕ) :
    mono (point (c x) x) m =
      (x 0^digit m 0*x 1^digit m 1*x 43^digit m 43)*mono (rest x) m := by
  have hh (i : ℕ) : point (c x) x i =
      ((if i = 0 then x 0 else 1)*(if i = 1 then x 1 else 1)*
        (if i = 43 then x 43 else 1))*rest x i := by
    unfold rest
    split_ifs <;> first | omega | subst i; simp [point,order,Pole.up,Polar.grade] | simp
  have hp (i j : ℕ) : (if i = j then x j else 1)^digit m i =
      if i = j then x j^digit m i else 1 := by split <;> simp
  rw [mono_eq_prod _ (le_max_right 49 m),mono_eq_prod _ (le_max_right 49 m)]
  simp only [hh,mul_pow,Finset.prod_mul_distrib,hp,Finset.prod_ite_eq',Finset.mem_range]
  simp only [ite_eq_left (show 0 < max 49 m by omega),
    ite_eq_left (show 1 < max 49 m by omega),ite_eq_left (show 43 < max 49 m by omega)]

theorem scale_mono (x : ℕ → K) (m : ℕ) :
    c x^wt m*mono x m = mono (point (c x) x) m := by
  rw [mono_eq_prod _ (le_max_right 49 m),mono_eq_prod _ (le_max_right 49 m),
    ← sum_order m (le_max_left 49 m)]
  simp only [point,mul_pow,← pow_mul,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

namespace Chart

variable (h : Chart D x R)

include h

private theorem rest_mem : Polar.Contains R (rest x) Polar.ratesState := by
  have hall : ∀ j ∈ Polar.ratesState, j = 0 ∨ j = 1 ∨ j = 43 ∨ j = 4 ∨ j = 5 ∨ j = 12 ∨
      j = 40 ∨ j = 41 ∨ j = 42 ∨ j = 19 ∨ j = 20 ∨ j = 21 ∨ j = 22 ∨ j ∈ RowLift.consts := by
    decide +kernel
  intro j hj
  rcases hall j hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hc
  · exact R.one_mem
  · exact R.one_mem
  · exact R.one_mem
  · simp [rest,point,order,Pole.up,Polar.grade,h.cx]
  · simpa [rest,point,order,Pole.up,Polar.grade,c,u,Slice.ratio] using h.U
  · simpa [rest,point,order,Pole.up,Polar.grade,c,v,Slice.ratio] using h.V
  · simpa [rest,point,order,Pole.up,Polar.grade,c,a,Slice.ratio] using h.alpha
  · simpa [rest,point,order,Pole.up,Polar.grade,c,Slice.ratio] using h.beta
  · simpa [rest,point,order,Pole.up,Polar.grade,c,Slice.second] using h.jet
  · simpa [rest,point,order,Pole.up,Polar.grade] using h.coords (x 19) (by simp [compactCoords])
  · simpa [rest,point,order,Pole.up,Polar.grade] using h.coords (x 20) (by simp [compactCoords])
  · simpa [rest,point,order,Pole.up,Polar.grade] using h.coords (x 21) (by simp [compactCoords])
  · simpa [rest,point,order,Pole.up,Polar.grade] using h.coords (x 22) (by simp [compactCoords])
  have hfix : ∀ j ∈ RowLift.consts, ¬ (j = 0 ∨ j = 1 ∨ j = 43) ∧ order j = 0 := by
    decide +kernel
  obtain ⟨hn,ho⟩ := hfix j hc
  simpa [rest,hn,point,ho] using h.fixed (x j) (h.orbit.model.consts_ok _ hc)

private theorem kc : Vanish R x (x 0^2*c x^2) := by
  have he : x 0^2*c x^2 = y x*G x := by
    rw [conic h.orbit,← h.ki_eq,← mul_assoc,← mul_assoc,← mul_pow,h.orbit.model.guard_k,
      one_pow,one_mul]
  rw [he]
  exact h.Y₀.right h.G₀.mem

variable [CharZero K]

private theorem kz : Vanish R x (x 0^2*x 43) := by
  have he := h.Y₀
  rw [h.y_eq,mul_assoc] at he
  exact he.cancel (by norm_num) (h.inv_nat 24)

private theorem factor {e p r j : ℕ} (hp : p ≤ 2*j+r+2*(e/2)) (hn : e ≠ 0 ∨ j ≠ 0) :
    Vanish R x (c x^e*(x 0^p*x 1^r*x 43^j)) := by
  rw [balance h.orbit.model.guard_k _ _ hp]
  apply Vanish.right _ (pow_mem h.ki _)
  by_cases hj : j = 0
  · rw [hj,pow_zero,one_mul]
    by_cases he : e/2 = 0
    · rw [he,pow_zero,one_mul]
      exact h.C₀.pow (by omega)
    exact (h.kc.pow he).right (pow_mem h.C₀.mem _)
  exact ((h.kz.pow hj).right (pow_mem h.kc.mem _)).right (pow_mem h.C₀.mem _)

theorem tail_term {p : Packed} {d : ℕ} (hs : Polar.uses p Polar.ratesState = true)
    (hb : budget p d = true) {s : ℤ × ℕ} (hm : s ∈ p.terms) (hd : wt s.2 ≤ d)
    (hn : ¬ (wt s.2 = d ∧ digit s.2 43 = 0)) :
    Vanish R x (c x^d*((s.1:K)*mono x s.2)) := by
  have hp := Nat.ble_eq.mp (List.all_eq_true.mp hb _ hm)
  have hz := h.factor hp (by omega)
  have ht := Polar.term_mem h.rest_mem hs hm
  rw [mul_left_comm,show c x^d = c x^(d-wt s.2)*c x^wt s.2 by
    rw [← pow_add,Nat.sub_add_cancel hd],mul_assoc,scale_mono,split_mono,← mul_assoc (c x ^ _),
    mul_left_comm]
  exact hz.right ht

end Chart
end
end QS.IndependentClock.Horizon.Velocity
