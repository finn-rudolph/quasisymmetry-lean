module

public import QS.Proofs.CoreZeroGainCart
public import QS.Proofs.CoreZeroGainShrink
import Mathlib.Tactic.Ring
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The two Taylor estimates for a converging family of orbits.
A smooth coefficient vanishing on the core improves the leading
bounded derivative provided the lower derivatives are already small. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch.Travel

open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

variable {c : Patch} (a : c.Travel)

def value (f : Field) : Signal := fun v => a.scale v.1 * f (a.track.point v)

theorem val_change {f g : Field} (e : EqOn f g c.U) : a.value f =ᶠ[sweep] a.value g := by
  filter_upwards [a.track.mem] with v hv
  rw [value,value,e hv]

theorem val_add (f g : Field) : a.value (f+g) = a.value f + a.value g := by
  ext v
  exact mul_add _ _ _

theorem val_mul (g f : Field) : a.value (g*f) = a.track.raw g 0 0 0 * a.value f := by
  ext v
  exact mul_left_comm _ _ _

def big : c.Test where
  ok f := Bound (a.value f)
  change h e := h.congr (a.val_change e)
  add {f g} h k := by rw [a.val_add]; exact h.add k
  mul {f g} s h := by rw [a.val_mul]; exact (a.near.raw_bound s 0 0 0).mul h

def tiny : c.Test where
  ok f := Small (a.value f)
  change h e := h.congr (a.val_change e)
  add {f g} h k := by rw [a.val_add]; exact h.add k
  mul {f g} s h := by rw [a.val_mul]; exact right_small (a.near.raw_bound s 0 0 0) h

def Below (n : ℕ) (f : Field) := ∀ l, l < n → a.tiny.Jets l f

theorem improve {n : ℕ} {f g : Field} (h : a.big.Jets n f) (p : a.Below n f)
    (s : c.Sm g) (e : Small (a.track.raw g 0 0 0)) : a.tiny.Jets n (g*f) := by
  induction n generalizing f with
  | zero =>
    refine ⟨s.mul h.sm,fun l hl => ?_⟩
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    change Small (a.value (g*f))
    rw [a.val_mul]
    exact e.mul h.base
  | succ n ih =>
    refine Test.Jets.of_step (s.mul h.sm) ((p n (by omega)).mul s).base fun i => ?_
    have d : a.Below n (cart i f) := fun l hl => (p (l+1) (by omega)).step i
    exact (((p n (by omega)).mul (c.scart s i)).add
      (ih (h.step i) d)).eq (c.scart (s.mul h.sm) i) fun _ hp =>
        (c.basis.dir_mul s h.sm _ hp).symm

def Fitted (n : ℕ) : Prop := ∀ i : Fin 3, a.big.Jets n (fun p => delta c.b p i)

theorem component {n : ℕ} (h : a.Fitted n) {v : Spatial} (s : c.Sm v) :
    a.big.Jets n (c.component v) := by
  have e (i) := (h i).mul ((c.scoord s i).div c.sN fun _ hp => c.nn hp)
  refine (((e 0).add (e 1)).add (e 2)).eq (c.scomp s) ?_
  intro p _
  simp only [Patch.component,dot,Pi.add_apply,Pi.div_apply,Pi.mul_apply,inner_eq_coords]
  ring

theorem box {f : Field} {n : ℕ} (h : a.big.Jets n f) : a.track.Box f n :=
  fun i j k e => h.jet i j k e

theorem errors {f : Field} {n m : ℕ} (h : a.tiny.Jets n f) (l : m ≤ n) :
    Motion.negligible a.track f m :=
  fun i j k e => h.jet i j k (by unfold wt at *; omega)

def Defect (n : ℕ) : Prop := ∀ i : Fin 3, a.tiny.Jets n (c.defect * cart i c.ψ)

theorem small_row (h : a.Defect 11) {v : Spatial} (s : c.Sm v)
    {f : Field} (e : EqOn f (c.multiplier v * c.defect) c.U) {m : ℕ} (hm : m ≤ 11) :
    Motion.negligible a.track f m := by
  have t (i : Fin 3) := (h i).mul ((c.scoord s i).neg.div c.sd fun _ hp => c.dn hp)
  have j : a.tiny.Jets 11 (c.multiplier v * c.defect) := by
    refine (((t 0).add (t 1)).add (t 2)).eq ((c.smultr s).mul c.sdefect) ?_
    intro p hp
    have u : lift v p = (v p 0) • ((0,EuclideanSpace.single 0 1):Pair) +
        (v p 1) • ((0,EuclideanSpace.single 1 1):Pair) +
        (v p 2) • ((0,EuclideanSpace.single 2 1):Pair) := by
      apply Prod.ext
      · simp [lift]
      · exact E3.eq_sum_single _
    simp only [multiplier,Pi.mul_apply,Pi.add_apply,Pi.div_apply,Pi.neg_apply,
      cart,dir,u,map_smul,map_add,smul_eq_mul]
    ring
  intro i j' k l
  apply (a.errors j hm i j' k l).congr
  filter_upwards [a.track.mem] with v hv
  exact congrArg (a.track.scale v.1 * ·) (c.basis.jet_eq e i j' k hv).symm

theorem input (p : a.Fitted 13) (h : a.Defect 11) : a.Input :=
  ⟨a.box (a.component p c.sX),a.box (a.component p c.sY),a.box (a.component p c.sD),
    a.small_row h c.sX c.rowF (by decide),a.small_row h c.sY c.rowG (by decide),
    a.small_row h c.sD c.rowE (by decide)⟩

end
end QS.CoreZero.Cylinder.Patch.Travel
