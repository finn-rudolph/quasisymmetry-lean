module

public import QS.Proofs.ZeroJoinHighWronskian
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Flux order and the rescaled observation for `IsodynamicJoinTests` at nonzero pairing.

* `Zp p X n a`: the flux order of `a` is at least `n`, with `Zp_iff`,
  the ideal `Zideal`, `coeff`, `prod_order` and `minor`, `smooth`.
* `Layer₀`: `Layer` with `c = 0` and the rescaling by `W`; `Good.advance` turns
  `Row.next` into `Row.advance` for the derivation `E = W D`, and `obstruction₀`
  applies `Row.wronskian` to the observation `Row.obstruction`. -/

@[expose] public section

open QS.Meridian.High

namespace QS.IsoJoin


/-! ## Flux order in the jet domain -/
section Orders

variable {R K : Type} [CommRing R] [Field K] (p : R →+* K) (X : R →+ R)

/-- `Zp p X n a`: `a` has flux order at least `n`. -/
def Zp : ℕ → R → Prop
  | 0, _ => True
  | n+1, a => p a = 0 ∧ Zp n (X a)

variable {p X}

theorem Zp_iff (n : ℕ) (a : R) : Zp p X n a ↔ ∀ i < n, p ((⇑X)^[i] a) = 0 := by
  induction n generalizing a with
  | zero => simp [Zp]
  | succ n ih =>
    rw [Zp, ih]
    constructor
    · rintro ⟨h0, h1⟩ i hi
      cases i with
      | zero => exact h0
      | succ i => rw [Function.iterate_succ_apply]; exact h1 i (by omega)
    · intro h
      exact ⟨h 0 (by omega), fun i hi => by
        have := h (i+1) (by omega); rwa [Function.iterate_succ_apply] at this⟩

theorem Zp_zero (n : ℕ) : Zp p X n 0 := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨map_zero p, by rw [map_zero]; exact ih⟩

theorem Zp_add {n : ℕ} {a b : R} (ha : Zp p X n a) (hb : Zp p X n b) : Zp p X n (a+b) := by
  rw [Zp_iff] at *; intro i hi; rw [iterate_map_add, map_add, ha i hi, hb i hi, add_zero]

theorem Zp_mono {n : ℕ} {a : R} (ha : Zp p X (n+1) a) : Zp p X n a := by
  rw [Zp_iff] at *; exact fun i hi => ha i (by omega)

variable (hX : ∀ a b, X (a*b) = X a * b + a * X b)
include hX

/-- Multiplication by any element preserves the lower bound on flux order. -/
theorem Zp_mul {n : ℕ} (c : R) {a : R} (ha : Zp p X n a) : Zp p X n (c*a) := by
  induction n generalizing c a with
  | zero => trivial
  | succ n ih =>
    obtain ⟨h0, h1⟩ := ha
    refine ⟨by rw [map_mul, h0, mul_zero], ?_⟩
    rw [hX]
    exact Zp_add (ih (X c) (Zp_mono ⟨h0, h1⟩)) (ih c h1)

/-- At order `n`, only the value of the multiplier contributes. -/
theorem coeff (n : ℕ) (a : R) {d : R} (hd : Zp p X n d) :
    p ((⇑X)^[n] (a*d)) = p a * p ((⇑X)^[n] d) := by
  induction n generalizing a d with
  | zero => simp
  | succ n ih =>
    have hd' : Zp p X n d := Zp_mono hd
    have hz : p ((⇑X)^[n] d) = 0 := (Zp_iff (n+1) d).mp hd n (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hX, iterate_map_add, map_add,
      ih _ hd', ih _ hd.2, hz, mul_zero, zero_add]

/-- The order and leading coefficient of a product, by Pascal's rule. -/
theorem prod_order (m n : ℕ) {a d : R} (ha : Zp p X m a) (hd : Zp p X n d) :
    Zp p X (m+n) (a*d) ∧
      p ((⇑X)^[m+n] (a*d)) = ((m+n).choose m : K) * p ((⇑X)^[m] a) * p ((⇑X)^[n] d) := by
  induction m generalizing n a d with
  | zero =>
    refine ⟨by simpa using Zp_mul hX a hd, ?_⟩
    simp only [zero_add, Nat.choose_zero_right, Nat.cast_one, one_mul, Function.iterate_zero, id]
    exact coeff hX n a hd
  | succ m ihm =>
    induction n generalizing a d with
    | zero =>
      refine ⟨by rw [mul_comm]; simpa using Zp_mul hX d ha, ?_⟩
      simp only [add_zero, Nat.choose_self, Nat.cast_one, one_mul, Function.iterate_zero, id]
      rw [mul_comm a d, coeff hX (m+1) d ha, mul_comm]
    | succ n ihn =>
      obtain ⟨a0, a1⟩ := ha
      obtain ⟨d0, d1⟩ := hd
      have h₁ := ihm (n+1) a1 ⟨d0, d1⟩
      have h₂ := ihn (a := a) (d := X d) ⟨a0, a1⟩ d1
      rw [show m + (n+1) = m+1+n by omega] at h₁
      refine ⟨⟨by rw [map_mul, a0, zero_mul], ?_⟩, ?_⟩
      · show Zp p X (m+1+n) (X (a*d))
        rw [hX]; exact Zp_add h₁.1 h₂.1
      · rw [show m+1+(n+1) = (m+1+n)+1 by omega, Function.iterate_succ_apply, hX,
          iterate_map_add, map_add, h₁.2, h₂.2]
        simp only [Function.iterate_succ_apply]
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring

/-- The consequence of `prod_order` used for `Layer₀.minor`. -/
theorem minor [CharZero K] (n : ℕ) {a b c d : R} (ha : Zp p X n a) (hb : Zp p X n b)
    (hc : Zp p X n c) (hd : Zp p X n d) (h : a*d - b*c = 0) :
    p ((⇑X)^[n] a) * p ((⇑X)^[n] d) - p ((⇑X)^[n] b) * p ((⇑X)^[n] c) = 0 := by
  have e₁ := (prod_order hX n n ha hd).2
  have e₂ := (prod_order hX n n hb hc).2
  have hz : p ((⇑X)^[n+n] (a*d)) - p ((⇑X)^[n+n] (b*c)) = 0 := by
    rw [← map_sub, ← iterate_map_sub, h, iterate_map_zero, map_zero]
  rw [e₁, e₂] at hz
  have hn : ((n+n).choose n : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  apply mul_left_cancel₀ hn
  linear_combination hz

/-- When the lower coefficients are tangentially constant, `T a` has flux order at least `n` and its
coefficient at `n` is the tangential derivative of that of `a`. -/
theorem smooth (T : R →+ R) (DK : K →+ K) (κ : R)
    (hcomm : ∀ a, X (T a) = T (X a) + κ * T a) (hmap : ∀ a, DK (p a) = p (T a))
    (n : ℕ) (a : R) (h : ∀ i < n, DK (p ((⇑X)^[i] a)) = 0) :
    Zp p X n (T a) ∧ p ((⇑X)^[n] (T a)) = DK (p ((⇑X)^[n] a)) := by
  induction n generalizing a with
  | zero => exact ⟨trivial, by simp [hmap]⟩
  | succ n ih =>
    have hA := ih a (fun i hi => h i (by omega))
    have hB := ih (X a) (fun i hi => by
      have := h (i+1) (by omega); rwa [Function.iterate_succ_apply] at this)
    refine ⟨⟨by rw [← hmap]; simpa using h 0 (by omega), ?_⟩, ?_⟩
    · rw [hcomm]; exact Zp_add hB.1 (Zp_mul hX κ hA.1)
    · rw [Function.iterate_succ_apply, hcomm, iterate_map_add, map_add, hB.2,
        coeff hX n κ hA.1, hA.2, h n (by omega), mul_zero, add_zero, Function.iterate_succ_apply]

/-- The ideal of elements of flux order at least `n`. -/
def Zideal (n : ℕ) : Ideal R where
  carrier := {a | Zp p X n a}
  zero_mem' := Zp_zero n
  add_mem' := Zp_add
  smul_mem' c _ h := Zp_mul hX c h

end Orders

/-! ## The rescaled layer -/

structure Layer₀ (R K : Type) [CommRing R] [Field K] where
  g : Block R
  J : R
  H : R
  T : R →+ R
  p : R →+* K
  D : K →+ K
  Z : Ideal R
  Y : R →+ K
  F : K
  W : K
  prod : ∀ a b, D (a*b) = D a*b + a*D b
  ker : ∀ a ∈ Z, p a = 0
  smooth : ∀ a ∈ Z, T a ∈ Z
  coeff : ∀ a b, b ∈ Z → Y (a*b) = p a * Y b
  minor : ∀ a ∈ Z, ∀ b ∈ Z, ∀ c ∈ Z, ∀ d ∈ Z, a*d-b*c = 0 → Y a*Y d - Y b*Y c = 0
  dp : ∀ a, p (g.d*T a) = p g.i * D (p a)
  dy : ∀ a ∈ Z, Y (g.d*T a) = p g.i * D (Y a)
  pa : p g.a * W = p g.i * D W
  pt : p g.t * W = p g.i * D W
  hW : W ≠ 0
  zH : H ∈ Z
  yH : Y H = F * p J

namespace Layer₀

variable {R K : Type} [CommRing R] [Field K] (h : Layer₀ R K)
open Row

def Good (l : Row R) := l.w ∈ h.Z ∧ l.r ∈ h.Z

def out (l : Row R) : Row K :=
  ⟨h.W*h.p l.s, h.W*(h.Y l.w - h.F*h.p l.s), h.p l.u, h.Y l.r - h.F*h.p l.u⟩

def E : K →+ K where
  toFun x := h.W * h.D x
  map_zero' := by rw [map_zero, mul_zero]
  map_add' x y := by rw [map_add, mul_add]

theorem E_eq (x : K) : h.E x = h.W * h.D x := rfl

theorem E_prod (a b : K) : h.E (a*b) = h.E a*b + a*h.E b := by
  rw [E_eq, E_eq, E_eq, h.prod]; ring

theorem start : h.Good (initial h.J h.H) := ⟨h.zH, h.Z.zero_mem⟩

theorem out_start : h.out (initial h.J h.H) = initial (h.W * h.p h.J) 0 := by
  simp only [out, initial, h.yH, map_zero, mul_zero, sub_self]

variable {h} {l q k : Row R}

theorem Good.step (hl : h.Good l) : h.Good (l.next h.T h.g) :=
  ⟨h.Z.add_mem (h.Z.mul_mem_left _ (h.smooth _ hl.1)) (h.Z.mul_mem_right _ hl.1),
    h.Z.add_mem (h.Z.mul_mem_left _ (h.smooth _ hl.2)) (h.Z.mul_mem_right _ hl.1)⟩

theorem Good.advance (hl : h.Good l) :
    h.out (l.next h.T h.g) = Row.advance h.E (h.p h.g.i / h.W) (h.E h.F) (h.out l) := by
  have hs : h.p (l.next h.T h.g).s = h.p h.g.i * h.D (h.p l.s) + h.p l.s * h.p h.g.a := by
    rw [next, map_add, map_add, h.dp, map_mul, map_mul, h.ker _ hl.1, zero_mul, add_zero]
  have hw : h.Y (l.next h.T h.g).w = h.p h.g.i * h.D (h.Y l.w) + h.p h.g.t * h.Y l.w := by
    rw [next, map_add, h.dy _ hl.1, mul_comm l.w, h.coeff _ _ hl.1]
  have hu : h.p (l.next h.T h.g).u = h.p h.g.i * h.D (h.p l.u) + h.p l.s * h.p h.g.i := by
    rw [next, map_add, map_add, h.dp, map_mul, map_mul, h.ker _ hl.2, zero_mul, add_zero]
  have hr : h.Y (l.next h.T h.g).r = h.p h.g.i * h.D (h.Y l.r) + h.p h.g.i * h.Y l.w := by
    rw [next, map_add, h.dy _ hl.2, mul_comm l.w, h.coeff _ _ hl.1]
  have key : h.p h.g.i / h.W * h.W = h.p h.g.i := div_mul_cancel₀ _ h.hW
  simp only [out, Row.advance, E_eq, hs, hw, hu, hr, h.prod, map_sub, map_add, Row.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (h.p l.s) * h.pa -
      (h.D h.W * h.p l.s + h.W * h.D (h.p l.s)) * key
  · linear_combination (h.Y l.w) * h.pt - (h.F * h.p l.s) * h.pa -
      (h.D h.W * h.Y l.w - h.D h.W * h.F * h.p l.s + h.W * h.D (h.Y l.w)
        - h.W * h.F * h.D (h.p l.s)) * key
  · linear_combination -(h.D (h.p l.u) + h.p l.s) * key
  · linear_combination -(h.D (h.Y l.r) - (h.D h.F * h.p l.u + h.F * h.D (h.p l.u))
      + (h.Y l.w - h.F * h.p l.s) + h.D h.F * h.p l.u) * key

theorem Good.wy (hl : h.Good l) :
    h.Y (h.J*l.w - h.H*l.s) = h.p h.J * ((h.out l).w / h.W) := by
  rw [map_sub, h.coeff _ _ hl.1, mul_comm h.H, h.coeff _ _ h.zH, h.yH, out]
  dsimp only
  rw [mul_div_cancel_left₀ _ h.hW]
  ring

theorem Good.w_mem (hl : h.Good l) : h.J*l.w - h.H*l.s ∈ h.Z :=
  h.Z.sub_mem (h.Z.mul_mem_left _ hl.1) (h.Z.mul_mem_right _ h.zH)

theorem Good.left_mem (hq : h.Good q) (hl : h.Good l) : left h.J h.H q l ∈ h.Z :=
  h.Z.sub_mem (h.Z.mul_mem_left _ hl.w_mem) (h.Z.mul_mem_left _ hq.w_mem)

theorem Good.left_eq (hq : h.Good q) (hl : h.Good l) :
    h.Y (left h.J h.H q l) =
      h.p h.J * ((h.out q).u*(h.out l).w-(h.out l).u*(h.out q).w) / h.W := by
  rw [left, map_sub, h.coeff _ _ hl.w_mem, h.coeff _ _ hq.w_mem, hq.wy, hl.wy]
  simp only [out]
  ring

theorem Good.right_mem (hq : h.Good q) (hl : h.Good l) : right h.J q l ∈ h.Z :=
  h.Z.mul_mem_left _ (h.Z.sub_mem (h.Z.mul_mem_left _ hl.2) (h.Z.mul_mem_left _ hq.2))

theorem Good.right_eq (hq : h.Good q) (hl : h.Good l) :
    h.Y (right h.J q l) = h.p h.J*((h.out q).u*(h.out l).r-(h.out l).u*(h.out q).r) := by
  rw [right, h.coeff _ _ (h.Z.sub_mem (h.Z.mul_mem_left _ hl.2) (h.Z.mul_mem_left _ hq.2)),
    map_sub, h.coeff _ _ hl.2, h.coeff _ _ hq.2]
  simp only [out]
  ring

theorem Good.pivot (hq : h.Good q) (hl : h.Good l) (hk : h.Good k) (hj : h.p h.J ≠ 0)
    (hp : Row.minor h.J h.H q l k = 0) : Row.pivot (h.out q) (h.out l) (h.out k) = 0 := by
  have he := h.minor _ (hq.left_mem hl) _ (hq.right_mem hl) _ (hq.left_mem hk) _
    (hq.right_mem hk) hp
  rw [hq.left_eq hl, hq.right_eq hl, hq.left_eq hk, hq.right_eq hk] at he
  have hc : h.p h.J ^ 2 / h.W ≠ 0 := div_ne_zero (pow_ne_zero 2 hj) h.hW
  apply mul_left_cancel₀ hc
  unfold Row.pivot
  rw [mul_zero]
  linear_combination he

/-- Vanishing of the observation obstruction gives the Wronskian identity
`3 (E² F)² = 2 (E F) (E³ F)` on the rescaled layer. -/
theorem obstruction₀ (hi : h.p h.g.i ≠ 0) (hj : h.p h.J ≠ 0)
    (hz : Row.obstruction h.T h.g h.J h.H = 0) :
    3*(h.E (h.E h.F))^2 - 2*h.E h.F*h.E (h.E (h.E h.F)) = 0 := by
  have q := h.start.step
  have l := q.step
  exact Row.wronskian h.E h.E_prod _ _ (div_ne_zero hi h.hW) (mul_ne_zero h.hW hj) _ _ _
    (by rw [← h.out_start]; exact h.start.advance) q.advance l.advance (q.pivot l l.step hj hz)

end Layer₀
end QS.IsoJoin
