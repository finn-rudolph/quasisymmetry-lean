module

public import QS.Lib.IndependentClockDimensionEulerLimits

/-! A leading coefficient test on a differential ring. Only the
coefficients that occur in the elimination need limiting values.
Each nonzero pivot must lift to a unit. -/

@[expose] public section

namespace QS.IndependentClock.Direction

open AtPole

variable {K : Type*} [CommRing K]

def At (o : K → ℚ → Prop) (x : K) (r : ℚ) := o x r

structure Probe (D : Derivation ℤ K K) (o : K → ℚ → Prop) : Prop where
  num : ∀ n : ℕ, [n.AtLeastTwo] → At o (OfNat.ofNat n) (OfNat.ofNat n)
  zero : At o 0 0
  sum : ∀ {x y r s}, At o x r → At o y s → At o (x+y) (r+s)
  opp : ∀ {x r}, At o x r → At o (-x) (-r)
  prod : ∀ {x y r s}, At o x r → At o y s → At o (x*y) (r*s)
  derived : ∀ {x r}, At o x r → At o (D x) 0
  unit : ∀ {x r}, At o x r → r ≠ 0 → IsUnit x
  log : ∀ {x r}, At o x r → r ≠ 0 → ∃ z, z*x = D x ∧ At o z 0

variable {o : K → ℚ → Prop} {D : Derivation ℤ K K} (h : Probe D o)
  {x y : K} {r s : ℚ}

include h

theorem At.add (hx : At o x r) (hy : At o y s) : At o (x+y) (r+s) := h.sum hx hy

theorem At.neg (hx : At o x r) : At o (-x) (-r) := h.opp hx

theorem At.sub (hx : At o x r) (hy : At o y s) : At o (x-y) (r-s) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.sum hx (h.opp hy)

theorem At.mul (hx : At o x r) (hy : At o y s) : At o (x*y) (r*s) := h.prod hx hy

theorem At.square (hx : At o x r) : At o (x^2) (r^2) := by
  rw [sq,sq]; exact h.prod hx hx

theorem At.euler (hx : At o x r) : At o (D x) 0 := h.derived hx

theorem At.cancel (hx : At o x r) (hr : r ≠ 0) (he : x*y = 0) : y = 0 := by
  obtain ⟨z,hz⟩ := isUnit_iff_exists_inv.mp (h.unit hx hr)
  rw [← one_mul y,← hz,mul_right_comm,he,zero_mul]

omit h in
theorem probe {L : Type*} [Field L] [CharZero L] {d : Derivation ℤ L L} {v : L → ℚ}
    (p : Horizon d v) : Probe d (Near v) := by
  refine ⟨fun n _ => Near.num v n,Near.zero v,fun hx hy => Near.add p hx hy,
    fun hx => Near.neg p hx,fun hx hy => Near.mul p hx hy,
    fun hx => Near.euler p hx,fun hx hr => isUnit_iff_ne_zero.mpr (Near.unit p hx hr).1,?_⟩
  intro x r hx hr
  have he := p.log x
  rw [Near.exp_zero p hx hr] at he
  exact ⟨_,logD_mul d x,he⟩

end QS.IndependentClock.Direction
