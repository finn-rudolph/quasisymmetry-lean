module

public import QS.Lib.ActiveClockFieldPacked
import QS.Lib.RowLiftAltLaurent
import Mathlib.Tactic.Ring

/-! A single calculation will be evaluated on two sections.
The four pivot deviations, after subtracting their linear solutions,
are in slots 1–4. Slots 5,6 are c,W and slot 7 is y/3648.
In both evaluations the first six entries annihilate every normal.
Only the square of slot 7 can survive. Its coefficient sees the
boundary values of inverse curvature and the first cosine.
Slot zero is a square root of −1 constructed on the section. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open ActiveClock Cert Packed

noncomputable section

def small := [1,2,3,4,5,6]
def allNormals := 7 :: small

structure Cut {T : Type*} [CommRing T] (s : ℕ → T) : Prop where
  sq : s 0 ^ 2 = -1
  error : ∀ i ∈ small, ∀ j ∈ allNormals, s i * s j = 0
  cube : s 7 ^ 3 = 0
  curvature : s 7 ^ 2 * s 8 = 0
  phase : s 7 ^ 2 * s 9 = 0

namespace Cut

def killed (m : ℕ) : Bool :=
  (Nat.ble 2 (digit m 7) && (Nat.ble 3 (digit m 7) || Nat.blt 0 (digit m 8 + digit m 9))) ||
  small.any fun i => Nat.blt 0 (digit m i) &&
    allNormals.any fun j => Nat.blt 0 (digit (m-256^i) j)

/-- Reduce a power of j using j² = −1 and collect equal codes. -/
def reduce (t : ℤ × ℕ) : CPoly :=
  bif killed t.2 then [] else
    let n := digit t.2 0 / 2
    [(t.1 * (-1)^n, t.2 - 2*n)]

def trim (p : Packed) : Packed := ⟨sumAll (p.terms.map reduce),p.ok⟩

variable {T : Type*} [CommRing T] {s : ℕ → T} (h : Cut s)

include h

theorem mono_zero {m : ℕ} (hm : killed m = true) : mono s m = 0 := by
  simp only [killed,Bool.or_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.blt_eq,
    List.any_eq_true] at hm
  rcases hm with ⟨hd,hc|hc⟩|⟨i,hi,hd,j,hj,hj'⟩
  · rw [(RowLiftAlt.mono_sub_units s _ _ hc).1,h.cube,mul_zero]
  · obtain ⟨he,hu⟩ := RowLiftAlt.mono_sub_units s _ _ hd
    rw [he]
    by_cases hz : digit m 8 = 0
    · have hp : digit (m-2*256^7) 9 ≠ 0 := by rw [hu _ (by decide)]; omega
      rw [mono_sub_unit s hp,mul_assoc,mul_comm (s 9),h.phase,mul_zero]
    have hp : digit (m-2*256^7) 8 ≠ 0 := by rw [hu _ (by decide)]; exact hz
    rw [mono_sub_unit s hp,mul_assoc,mul_comm (s 8),h.curvature,mul_zero]
  rw [mono_sub_unit s hd.ne',mono_sub_unit s hj'.ne',mul_assoc,mul_comm (s j),
    h.error _ hi _ hj,mul_zero]

private theorem reduce_val (t : ℤ × ℕ) : eval s (reduce t) = (t.1:T)*mono s t.2 := by
  unfold reduce
  cases he : killed t.2
  · let n := digit t.2 0 / 2
    have hs := (RowLiftAlt.mono_sub_units s (2*n) t.2
      (show 2*n ≤ digit t.2 0 by unfold n; omega)).1
    rw [pow_mul,h.sq,pow_zero,mul_one] at hs
    simp only [Bool.cond_false,eval_cons,eval_nil,add_zero,Int.cast_mul,Int.cast_pow,
      Int.cast_neg,Int.cast_one]
    rw [hs]
    unfold n
    ring
  rw [h.mono_zero he,mul_zero]
  exact eval_nil s

theorem trim_val (p : Packed) : val s (trim p) = val s p := by
  unfold val trim
  dsimp only
  rw [eval_sumAll]
  induction p.terms with
  | nil => simp [eval_nil]
  | cons a l ih => rw [List.map_cons,sumEval_cons,reduce_val h,ih,eval_cons]

theorem mul {p q : Packed} {a b : T} (hp : Gives s p a) (hq : Gives s q b) :
    Gives s (trim (times p q)) (a*b) := fun ho => (h.trim_val _).trans (hp.mul hq ho)

end Cut
end
end QS.IndependentClock.Horizon.Fiber
