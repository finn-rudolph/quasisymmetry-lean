module

public import QS.Proofs.CoreZeroGainDrift
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Differentiate along a field with a double zero. The top two
orders are allowed to be bounded with respect to the scale. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch.Travel

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

variable {c : Patch} (a : c.Travel)

theorem short_small {n : ℕ} {g : Field} (s : c.Short n g) (h : n ≤ 3) :
    Small (a.track.raw g 0 0 0) :=
  a.near.raw_small s.smooth _ _ _ fun _ hp => s.small h hp

theorem twice {n : ℕ} {f g : Field} (h : a.big.Jets n f)
    (p : ∀ l, l+1 < n → a.tiny.Jets l f) (s : c.Short 1 g) :
    a.tiny.Jets n (g*f) := by
  induction n generalizing f with
  | zero => exact a.improve h (fun _ hl => by omega) s.smooth (a.short_small s (by decide))
  | succ n ih =>
    have z (i) : a.tiny.Jets n (cart i g*f) :=
      a.improve (h.trim (Nat.le_succ _)) (fun l hl => p l (by omega))
        (c.scart s.smooth i) (a.short_small (s.step i) (by decide))
    have b : a.tiny.ok (g*f) := by
      change Small (a.value (g*f))
      rw [a.val_mul]
      exact (a.short_small s (by decide)).mul h.base
    refine Test.Jets.of_step (s.smooth.mul h.sm) b fun i => ?_
    have o := ih (h.step i) (fun l hl => (p (l+1) (by omega)).step i)
    exact ((z i).add o).eq (c.scart (s.smooth.mul h.sm) i)
      fun _ hp => (c.basis.dir_mul s.smooth h.sm _ hp).symm

theorem advect {n : ℕ} {f : Field} (h : a.big.Jets (n+1) f) (p : a.Below n f) :
    a.tiny.Jets n (dir (lift c.H) f) := by
  have d (i) := a.twice (h.step i) (fun l hl => (p (l+1) hl).step i) (c.H_short i)
  refine (((d 0).add (d 1)).add (d 2)).eq (c.basis.dir_smooth h.sm (c.slift c.sH)) ?_
  intro p _
  simp only [Pi.add_apply,Pi.mul_apply,cart,dir,lift_split c.H p,map_smul,map_add,smul_eq_mul]

theorem small_source (b : a.Fitted 13) {n : ℕ} (l : n ≤ 11)
    (p : ∀ m, m < n → a.Defect m) (i : Fin 3) :
    a.tiny.Jets n (c.source i) := by
  have d (j : Fin 3) : a.big.Jets (n+1) (c.alpha j) :=
    (a.defect_big (n := 12) b j).trim (by omega)
  have z (j : Fin 3) : a.Below n (c.alpha j) := fun m hm => p m hm j
  have e (j) : a.tiny.Jets n (c.Hder i j*c.alpha j) :=
    a.improve ((d j).trim (Nat.le_succ _)) (z j)
      ((c.H_short j).step i).smooth (a.short_small ((c.H_short j).step i) (by decide))
  have k := (a.advect (d i) (z i)).add (((e 0).add (e 1)).add (e 2))
  refine (k.mul (c.sSq.inv (fun _ hp => c.sq_ne hp))).eq (c.sSource i) ?_
  intro y hy
  rw [Pi.mul_apply,c.rate_row i hy,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_left₀ (c.sq_ne hy)]

end
end QS.CoreZero.Cylinder.Patch.Travel
