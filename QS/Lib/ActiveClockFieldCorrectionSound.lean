module

public import QS.Lib.ActiveClockFieldCorrection
public import QS.Lib.ActiveClockFieldDirectionSound
import Mathlib.Tactic.Ring

/-! Soundness of truncated substitutions, including the auxiliary rule
on multiples of the parameter. -/

@[expose] public section

namespace QS.ActiveClock.Polar

open Packed Cert RowLift

variable {R : Type*} [CommRing R] {x : ℕ → R}

structure Corrected (x : ℕ → R) : Prop extends Chart x (x 50) where
  j : x 49 ^ 2 = -1
  t : x 50 ^ 2 = 0
  w : x 41 = -x 49 + x 50 * x 51
  s : x 42 = 2*x 49 + x 50 * x 52

namespace Corrected

variable (c : Corrected x) {q p : Packed} {n i : ℕ} {a : R}
include c

theorem short : ∀ r ∈ shortRules, Rule.Holds r x := by
  intro r hr
  apply rules_valid c.toChart c.j c.t
  simp only [shortRules, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [valid]

theorem change_values : ∀ b ∈ changes, Gives x b.2 (x b.1) := by
  intro b hb
  simp only [changes, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl
  · change Gives x _ (x 40)
    rw [c.a]; simpa using num x 1
  · change Gives x _ (x 41)
    rw [c.w]
    exact (var x 49).neg.add ((var x 50).mul (var x 51))
  · change Gives x _ (x 42)
    rw [c.s]
    simpa only [Int.cast_ofNat] using!
      ((num x 2).mul (var x 49)).add ((var x 50).mul (var x 52))

theorem shift (h : Layers x (x 50) q n a) : Gives x (shifted q n) a := by
  obtain ⟨b, hb⟩ := h
  rw [c.t, zero_mul, add_zero] at hb
  have he : Gives x (first q n) a := by
    rw [hb]
    exact (show Gives x (piece q (n+1)) (val x (piece q (n+1))) from fun _ => rfl).add
      ((var x 50).mul (show Gives x (piece q n) (val x (piece q n)) from fun _ => rfl))
  have h₁ : Gives x ((first q n).substs changes) a := fun ho =>
    (substs_val (first q n) c.change_values ho).trans (he (substs_ok ho))
  exact h₁.rewriteAll c.short

theorem trim_value (hp : Gives x p a) (hq : Gives x q (x i)) : Gives x (trim p i q) a := by
  have ht : Rule.Holds rT x := rules_valid c.toChart c.j c.t _ (by simp [valid])
  have hr : Rule.Holds (shortRule i q) x := by
    change Gives x _ ((↑(1 : ℤ))*(x 50*(x i*1)))
    rw [Int.cast_one, one_mul, mul_one]
    exact ((var x 50).mul hq).rewriteBy ht
  have h₀ := (hp.rewriteBy hr).rewriteBy hr
  have h₁ : Gives x (((p.rewriteBy (shortRule i q)).rewriteBy (shortRule i q)).subst i q) a :=
    fun h => (subst_val _ hq h).trans (h₀ (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp h).1).1)
  exact h₁.rewriteAll c.short

theorem trim3_value (hp : Gives x p a) : Gives x (trim3 p) a :=
  c.trim_value (c.trim_value (c.trim_value hp (c.shift c.dl)) (c.shift c.b)) (c.shift c.l)

theorem trim5_value (hp : Gives x p a) : Gives x (trim5 p) a :=
  c.trim3_value (c.trim_value (c.trim_value hp (c.shift c.ddl)) (c.shift c.db))

end Corrected

end QS.ActiveClock.Polar
