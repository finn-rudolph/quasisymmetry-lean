module

public import QS.Lib.ActiveClockFieldScaledFlow
public import QS.Lib.ActiveClockFieldLocal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The radial chart as a system over a differential local ring. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Cert Packed RowLift MomentField PressureRowModel

section

variable {R : Type*} [CommRing R]

/-- Two adjacent homogeneous layers, with an integral remainder. -/
def Layers (x : ℕ → R) (e : R) (q : Packed) (n : ℕ) (a : R) :=
  ∃ b, a = val x (piece q (n+1)) + e * val x (piece q n) + e ^ 2 * b

structure Chart (x : ℕ → R) (e : R) : Prop where
  a : x 40 = 1
  k : x 0 * x 1 = 1
  n : x 2 * x 3 = 1
  g : 24 * x 43 * (x 5 ^ 2 + x 12 ^ 2) = 1
  l : Layers x e L 0 (x 44)
  b : Layers x e B 1 (x 45)
  dl : Layers x e DL 1 (x 46)
  db : Layers x e DB 2 (x 47)
  ddl : Layers x e DDL 2 (x 48)
  m : Layers x e M 3 0
  v : Layers x e prolonged 3 0

structure Radial (x : ℕ → R) (e : R) (D : Derivation ℤ R R) : Prop extends Chart x e where
  ne : e ≠ 0
  nonunit : ¬IsUnit e
  units : ∀ a b : R, IsUnit (a+b) → IsUnit a ∨ IsUnit b
  numbers : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)
  de : D e = e * (2 - e * x 44)
  dw : D (x 41) = (2 - e * x 44) * x 41 + x 42
  dp : D (x 5) = x 5 - x 41 * x 12
  dy : D (x 12) = x 12 + x 41 * x 5
  dz : D (x 43) = -2 * x 43
  dk : e ∣ D (x 0)
  di : e ∣ D (x 1)
  dx : e ∣ D (x 4)
  dn : D (x 2) = 0
  dI : D (x 35) = 0

end

section

variable {K : Type*} [Field K] {x : ℕ → K} {e : K} {R : Subring K} {z : ℕ → R}
    {δ : Derivation ℤ K K} {o : K → ℚ}

theorem coe_number (A : Subring K) (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : A) : K) = OfNat.ofNat n := map_ofNat A.subtype n

theorem lift_layers {q : Packed} {n : ℕ} {a u : R}
    (hu : u.val = e) (hz : ∀ i ∈ allowed, (z i).val = scaled e x i)
    (hl : limit q (n+1) = true) (ha : a.val = e ^ (n+1) * val x q) :
    Layers z u q n a := by
  have he : e ∈ R := hu ▸ u.property
  have h : uses q allowed = true := (Bool.and_eq_true_iff.mp hl).1
  have hc : Contains R (scaled e x) allowed := fun i hi => hz i hi ▸ (z i).property
  obtain ⟨b, hb, hh⟩ := scaled_expansion he hc h hl
  refine ⟨⟨b, hb⟩, Subtype.ext ?_⟩
  have hm (m : ℕ) : (val z (piece q m)).val = val (scaled e x) (piece q m) :=
    (map_eval R.subtype z _).trans (piece_eq m h hz)
  simp only [ha, hh, Subring.coe_add, Subring.coe_mul, Subring.coe_pow, hm, hu]

theorem lift_chart {u : R} (hu : u.val = e)
    (hz : ∀ i ∈ allowed, (z i).val = scaled e x i)
    (h : Orbit x δ) (ha : e * x 40 = 1) : Chart z u := by
  have hf (i : ℕ) (hi : i ∈ fixedState) : (z i).val = x i := by
    have hall : ∀ j ∈ fixedState, j ∈ allowed ∧ grade j = 0 := by decide +kernel
    rw [hz _ (hall i hi).1, scaled, (hall i hi).2, pow_zero, one_mul]
  constructor
  · apply Subtype.ext
    rw [hz 40 (by decide), scaled, show grade 40 = 1 from rfl, pow_one, ha]
    rfl
  · apply Subtype.ext
    simp only [Subring.coe_mul, hf 0 (by decide), hf 1 (by decide), h.model.guard_k,
      Subring.coe_one]
  · apply Subtype.ext
    simp only [Subring.coe_mul, hf 2 (by decide), hf 3 (by decide), h.model.guard_nu,
      Subring.coe_one]
  · apply Subtype.ext
    simp only [Subring.coe_mul, Subring.coe_add, Subring.coe_pow, Subring.coe_one,
      hf 43 (by decide), hf 5 (by decide), hf 12 (by decide)]
    exact h.guard
  · apply lift_layers hu hz polar_limits.1
    rw [hz 44 (by decide), h.L_val L_ok]; rfl
  · apply lift_layers hu hz polar_limits.2
    rw [hz 45 (by decide), h.B_val B_ok]; rfl
  · apply lift_layers hu hz flow_support.2.2.2.1
    rw [hz 46 (by decide), h.DL_val]; rfl
  · apply lift_layers hu hz DB_check.2.1
    rw [hz 47 (by decide), h.DB_val]; rfl
  · apply lift_layers hu hz DDL_check.2.1
    rw [hz 48 (by decide), h.DDL_val]; rfl
  · apply lift_layers hu hz principal_check.1
    rw [h.M_eq, mul_zero]; rfl
  · apply lift_layers hu hz prolonged_check.2.1
    rw [h.prolonged_eq, mul_zero]; rfl

end

end QS.ActiveClock.Polar
