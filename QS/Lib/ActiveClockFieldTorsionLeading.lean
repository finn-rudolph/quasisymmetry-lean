module

public import QS.Lib.ActiveClockFieldTorsionChecks
public import QS.Lib.ActiveClockFieldTorsionPoint
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Apply the checked forms of Q₂ and C. -/

public section

namespace QS.ActiveClock.Torsion

open QS.ActiveClock.Torsion.Frame Packed MomentField

variable {K : Type*} [Field K] {x : ℕ → K} {δ : Derivation ℤ K K} {o : K → ℚ}

namespace Tame

theorem qlead_val (x : ℕ → K) : Gives x qlead
    (x 45 ^ 2 + 5*x 45*x 46 - 6*x 46 ^ 2 + 8*x 40*x 44*x 45 ^ 3 + 3*N x*x 44) := by
  have h := ((((var x 45).square.add ((num x 5).mul ((var x 45).mul (var x 46)))).add
    ((num x (-6)).mul (var x 46).square)).add
    ((num x 8).mul ((var x 40).mul ((var x 44).mul (cube_val x 45))))).add
    ((num x 3).mul ((var x 2).mul ((var x 1).square.mul (var x 44))))
  simpa only [Int.cast_ofNat, Int.cast_neg, N, sub_eq_add_neg, neg_mul, mul_assoc] using! h

variable [CharZero K] (p : Tame x δ o)
include p

theorem dv {t : ℚ} (ht : t ≤ 1/2) (hu : OrdGe o (x 45) t) (hv : OrdGe o (x 46) t) :
    Higher o (x 45 ^ 2 + 5*x 45*x 46 - 6*x 46 ^ 2 + 8*x 40*x 44*x 45 ^ 3 + 3*N x*x 44 -
      2*x 44*δ (x 46)) (t+t) := by
  have hh := high (r := t+t) p.order p.ints (p.uv_bound t hu hv) acc_check (by
    intro d n h
    simp only [smallQ, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
    have h₁ : (n : ℚ) ≤ 2 := by exact_mod_cast h.1
    have h₂ : 2 < 2*(d : ℚ) + n := by exact_mod_cast h.2
    nlinarith)
  have he := ((num x 4).mul (qlead_val x)).add p.acc_val.neg (accepts_ok acc_check)
  change val x errQ = _ at he
  rw [he] at hh
  apply p.remove (by decide : (4 : ℤ) ≠ 0)
  convert hh using 1
  push_cast
  ring

theorem diagonal (hu : OrdGe o (x 45) 0) (hv : OrdGe o (x 46) 0)
    (he : Higher o (x 45 - x 46) 0) :
    Higher o (x 45 ^ 2 * (x 45 ^ 2 + 1)) 0 := by
  let y := fun i => if i = 45 then x 45 else if i = 46 then x 45 else x i
  have he' : Initial o (x 46) (x 45) 0 :=
    ⟨hv, by simpa only [neg_sub] using he.neg p.order⟩
  have h := form (top := center) (r := 0) p.order p.ints
    (p.uv_form _ _ _ (Initial.refl hu) he') col_check (by
      intro d n _
      rcases Nat.eq_zero_or_pos d with hd | hd
      · left; simp [hd, center]
      · right; exact ⟨by simp [hd], Bool.eq_false_iff.mpr fun h => hd.ne' (Nat.eq_of_beq_eq_true h)⟩)
  have hi : Higher o (val y (keep col center)) 0 :=
    h.finish p.order (p.col_val (accepts_ok col_check))
  have hr := (num y (-13824)).mul ((var y 45).square.mul ((var y 45).square.add (num y 1)))
  have hl : Gives y (v 45) (y 46) := var y 45
  rw [(subst_val _ hl).checked hr diag_check] at hi
  rw [Int.cast_one] at hi
  exact p.remove (by decide : (-13824 : ℤ) ≠ 0) hi

theorem steep_form (hv : x 46 ≠ 0) (ht : o (x 46) = -1)
    (he : Higher o (x 45 - 2*x 46) (-1)) :
    Higher o (608*x 40*(x 44*x 46) + 17) 0 := by
  let y := fun i => if i = 45 then 2*x 46 else if i = 46 then x 46 else x i
  have h₂ : OrdGe o (2*x 46) (-1) := by
    simpa using p.order.ge_mul (p.ints 2) (OrdGe.of_eq ht)
  have hu : Initial o (x 45) (2*x 46) (-1) :=
    ⟨by simpa using p.order.ge_add he.ge h₂, he⟩
  have h := form (top := slope) (r := -4) p.order p.ints
    (p.uv_form _ _ _ hu (Initial.refl (OrdGe.of_eq ht))) col_check (by
      intro d n h
      have h₁ := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).1
      rcases h₁.eq_or_lt with rfl | hl
      · left; simp [slope]
      · right; refine ⟨?_, Bool.eq_false_iff.mpr fun h => hl.ne (Nat.eq_of_beq_eq_true h)⟩
        have h₂ : (n : ℚ) < 4 + d := by exact_mod_cast hl
        linarith)
  have hi : Higher o (val y (keep col slope)) (-4) :=
    h.finish p.order (p.col_val (accepts_ok col_check))
  have hr := (num y (-3072)).mul ((var y 46).square.square.mul
    (((num y 608).mul ((var y 40).mul ((var y 44).mul (var y 46)))).add (num y 17)))
  have hl : Gives y (times (const 2) (v 46)) (y 45) := by
    simpa only [Int.cast_ofNat] using! (num y 2).mul (var y 46)
  rw [(subst_val _ hl).checked hr steep_check] at hi
  have hh := p.remove (by decide : (-3072 : ℤ) ≠ 0) hi
  push_cast at hh
  have ht' : o ((x 46 ^ 2)^2) = -4 := by
    rw [p.order.pow (pow_ne_zero _ hv), p.order.pow hv, ht]; norm_num
  exact Higher.cancel_at p.order (pow_ne_zero _ (pow_ne_zero _ hv)) ht'
    (by rw [add_zero, mul_assoc (608 : K)]; exact hh)

theorem half_form (hu : OrdGe o (x 45) (1/2)) (hv : OrdGe o (x 46) (1/2)) :
    Higher o (5*x 45 ^ 2 + 13*x 45*x 46 + 10*N x*x 44) 1 := by
  have h := form (top := half) (r := 1) p.order p.ints
    (fun i hi => Initial.refl (p.uv_bound _ hu hv i hi)) col_check (by
      intro d n h
      have h₁ := Nat.ble_eq.mp (Bool.and_eq_true_iff.mp h).2
      rcases h₁.eq_or_lt with he | he
      · left; refine ⟨?_, by unfold half; rw [← he]; rfl⟩
        have h₂ : (2 : ℚ) = 2 * d + n := by exact_mod_cast he
        linarith
      · right; refine ⟨?_, Bool.eq_false_iff.mpr fun h => he.ne' (Nat.eq_of_beq_eq_true h)⟩
        have h₂ : (2 : ℚ) < 2 * d + n := by exact_mod_cast he
        linarith)
  have hi := h.finish p.order (p.col_val (accepts_ok col_check))
  have hr := (num x (-768)).mul ((((num x 5).mul (var x 45).square).add
    ((num x 13).mul ((var x 45).mul (var x 46)))).add
    ((num x 10).mul ((var x 2).mul ((var x 1).square.mul (var x 44)))))
  rw [(show Gives x (keep col half) (val x (keep col half)) from fun _ => rfl).checked hr
    small_check] at hi
  simpa only [N, Int.cast_ofNat, mul_assoc] using p.remove (by decide : (-768 : ℤ) ≠ 0) hi

end Tame

theorem AtY.leading [CharZero K] (p : AtY x δ o) : Leading x δ o := by
  have h := p.tame 0
  exact ⟨fun _ ht => h.dv ht, h.steep_form, h.diagonal, h.half_form⟩

end QS.ActiveClock.Torsion
