module

public import QS.Lib.IndependentClockSupportSeries
import Mathlib.Tactic.Ring

/-! A window records the available support and the terms that cannot
affect the comparison. Multiplication by Z preserves negligible terms,
but Z itself need not belong to the available support. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion PowerSeries

noncomputable section

structure Window (b : ℕ) where
  S : ℕ → ℤ → Prop
  J : ℕ → ℤ → Prop
  origin : S 0 0
  join : ∀ ⦃i n j m⦄, S i n → S j m → S (i+j) (n+m)
  inside : ∀ ⦃i n⦄, J i n → S i n
  absorb : ∀ ⦃i n j m⦄, J i n → S j m → J (i+j) (n+m)
  right : ∀ ⦃i n⦄, J i n → ∀ e, J (i+e) n
  tick : J 0 b

variable {b : ℕ} {w : Window b} {M : Type} [Field M]
  {x y x' y' : World M}

def Good (w : Window b) (x : World M) := Fits w.S x
def Small (w : Window b) (x : World M) := Fits w.J x

theorem Small.good (h : Small w x) : Good w x := Fits.mono h w.inside
theorem Small.add (h : Small w x) (g : Small w y) : Small w (x+y) := Fits.add h g
theorem Small.sub (h : Small w x) (g : Small w y) : Small w (x-y) := Fits.sub h g
theorem Small.zero : Small w (0 : World M) := Fits.zero
variable [CharZero M]

theorem Small.mul (h : Small w x) (g : Good w y) : Small w (x*y) :=
  Fits.product h g w.absorb
theorem Small.left (h : Small w x) (g : Good w y) : Small w (y*x) := mul_comm x y ▸ h.mul g
theorem Small.shift (h : Small w x) (e : ℕ) : Small w (x*X^e) :=
  Fits.product (W := w.J) h (Fits.z e (P := fun i n => i = e ∧ n = 0) ⟨rfl,rfl⟩)
    fun _ _ _ _ hx ⟨he,hz⟩ => by rw [he,hz,add_zero]; exact w.right hx e
omit [CharZero M] in
theorem Small.tick (w : Window b) : Small w (Expansion.embed (HahnSeries.single (b:ℤ) (1:M))) :=
  Fits.tick _ w.tick

section
omit [CharZero M]
theorem Good.zero : Good w (0 : World M) := Fits.zero
theorem Good.const (z : M) : Good w (scalar z) := Fits.const w.origin z
theorem Good.one : Good w (1 : World M) := by simpa only [map_one] using Good.const (w := w) (1:M)
theorem Good.int (z : ℤ) : Good w (z : World M) := by
  simpa only [map_intCast] using Good.const (w := w) (z:M)
theorem Good.nat (z : ℕ) : Good w (z : World M) := by
  simpa only [map_natCast] using Good.const (w := w) (z:M)
theorem Good.num (z : ℕ) [z.AtLeastTwo] : Good w (ofNat(z) : World M) := by
  simpa only [Nat.cast_ofNat] using Good.nat (w := w) (M := M) (ofNat(z))
theorem Good.add (h : Good w x) (g : Good w y) : Good w (x+y) := Fits.add h g
theorem Good.sub (h : Good w x) (g : Good w y) : Good w (x-y) := Fits.sub h g
theorem Good.neg (h : Good w x) : Good w (-x) := Fits.neg h
end
theorem Good.mul (h : Good w x) (g : Good w y) : Good w (x*y) := Fits.product h g w.join
theorem Good.pow (h : Good w x) (i : ℕ) : Good w (x^i) := by
  induction i with
  | zero => rw [pow_zero];exact .one
  | succ i ih => rw [pow_succ];exact ih.mul h
theorem Good.motion (h : Good w x) (g : Good w y) (e : ℕ) :
    Good w (Expansion.motion e b y x) :=
  Good.add (Fits.time h _) (g.mul (Fits.weighted h _))

/-- Multiplicative congruence on the available part of the series. -/
structure Same (w : Window b) (x y : World M) : Prop where
  good : Good w x
  diff : Small w (x-y)

omit [CharZero M] in
theorem Same.refl (h : Good w x) : Same w x x := ⟨h,by rw [sub_self]; exact .zero⟩

theorem Same.mul (h : Same w x x') (g : Same w y y') : Same w (x*y) (x'*y') := by
  have hh : Good w x' := by simpa using h.good.sub h.diff.good
  refine ⟨h.good.mul g.good,?_⟩
  rw [show x*y-x'*y' = (x-x')*y + x'*(y-y') by ring]
  exact (h.diff.mul g.good).add (g.diff.left hh)

theorem Same.pow (h : Same w x x') (i : ℕ) : Same w (x^i) (x'^i) := by
  induction i with
  | zero => rw [pow_zero,pow_zero];exact .refl .one
  | succ i ih => rw [pow_succ,pow_succ];exact ih.mul h

theorem Same.monomial {z z' : ℕ → World M} (h : ∀ i, Same w (z i) (z' i)) (m : ℕ) :
    Same w (Cert.mono z m) (Cert.mono z' m) := by
  suffices ∀ k, Same w (∏ i ∈ Finset.range k, z i^Cert.digit m i)
      (∏ i ∈ Finset.range k, z' i^Cert.digit m i) from this _
  intro k
  induction k with
  | zero => simp only [Finset.range_zero,Finset.prod_empty]; exact .refl .one
  | succ k ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    exact ih.mul ((h k).pow _)

end
end QS.ClockExclusion.Support
