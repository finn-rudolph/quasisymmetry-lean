module

public import QS.Proofs.CoreZeroGainTravel
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Module

/-! Cartesian jet bounds for smooth functions of a fit point and a
spatial point. The scale can include either an O or an o requirement. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch

open scoped ContDiff
open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

variable (c : Patch)

structure Test where
  ok : Field → Prop
  change : ∀ {f g}, ok f → EqOn f g c.U → ok g
  add : ∀ {f g}, ok f → ok g → ok (f+g)
  mul : ∀ {f g}, c.Sm g → ok f → ok (g*f)

namespace Test

variable {c} (t : c.Test)

structure Jets (n : ℕ) (f : Field) : Prop where
  sm : c.Sm f
  val : ∀ l : List (Fin 3), l.length ≤ n → t.ok (cartList l f)

namespace Jets

variable {t} {f g : Field} {n m : ℕ}

theorem base (h : t.Jets n f) : t.ok f := h.val [] (Nat.zero_le _)
theorem trim (h : t.Jets n f) (l : m ≤ n) : t.Jets m f :=
  ⟨h.sm,fun _ e => h.val _ (e.trans l)⟩

theorem step (h : t.Jets (n+1) f) (i : Fin 3) : t.Jets n (cart i f) := by
  have e (l : List (Fin 3)) : cartList l (cart i f) = cartList (l++[i]) f := by
    induction l with
    | nil => rfl
    | cons _ l ih => simp only [cartList,List.cons_append,ih]
  refine ⟨c.scart h.sm _,fun l hl => ?_⟩
  rw [e]
  exact h.val _ (by simpa)

theorem of_step (s : c.Sm f) (v : t.ok f)
    (h : ∀ i : Fin 3, t.Jets n (cart i f)) : t.Jets (n+1) f := by
  refine ⟨s,fun l hl => ?_⟩
  induction l using List.reverseRecOn with
  | nil => exact v
  | append_singleton l i _ =>
    have e (l : List (Fin 3)) : cartList (l++[i]) f = cartList l (cart i f) := by
      induction l with
      | nil => rfl
      | cons _ l ih => simp only [cartList,List.cons_append,ih]
    rw [e]
    exact (h i).val l (by simpa using hl)

theorem eq (h : t.Jets n f) (s : c.Sm g) (e : EqOn f g c.U) : t.Jets n g := by
  have p (l : List (Fin 3)) : EqOn (cartList l f) (cartList l g) c.U := by
    induction l with
    | nil => exact e
    | cons _ _ ih => exact c.basis.dir_eq ih _
  exact ⟨s,fun l hl => t.change (h.val _ hl) (p l)⟩

theorem add (h : t.Jets n f) (k : t.Jets n g) : t.Jets n (f+g) := by
  have p (l : List (Fin 3)) :
      EqOn (cartList l (f+g)) (cartList l f + cartList l g) c.U := by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons i l ih =>
      exact (c.basis.dir_eq ih _).trans fun _ hp =>
        c.basis.dir_add (c.scarts h.sm l) (c.scarts k.sm l) _ hp
  exact ⟨h.sm.add k.sm,fun l hl => t.change (t.add (h.val _ hl) (k.val _ hl)) (p l).symm⟩

theorem mul (h : t.Jets n f) (s : c.Sm g) : t.Jets n (g*f) := by
  induction n generalizing f g with
  | zero =>
    refine ⟨s.mul h.sm,fun l hl => ?_⟩
    obtain rfl : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    exact t.mul s h.base
  | succ n ih =>
    refine of_step (s.mul h.sm) (t.mul s h.base) (fun i => ?_)
    exact ((ih (h.trim (Nat.le_succ _)) (c.scart s i)).add
      (ih (h.step i) s)).eq (c.scart (s.mul h.sm) i) fun _ hp =>
        (c.basis.dir_mul s h.sm _ hp).symm

theorem sub (h : t.Jets n f) (k : t.Jets n g) : t.Jets n (f-g) :=
  (h.add (k.mul (contDiffOn_const (c := (-1:ℝ))))).eq (h.sm.sub k.sm)
    fun _ _ => by simp [sub_eq_add_neg]

theorem dir (h : t.Jets (n+1) f) {v : Spatial} (s : c.Sm v) :
    t.Jets n (Cylinder.dir (lift v) f) := by
  have d (i) := (h.step i).mul (c.scoord s i)
  refine (((d 0).add (d 1)).add (d 2)).eq
    (c.basis.dir_smooth h.sm (c.slift s)) ?_
  intro p hp
  have u : lift v p = (v p 0) • ((0,EuclideanSpace.single 0 1):Pair) +
      (v p 1) • ((0,EuclideanSpace.single 1 1):Pair) +
      (v p 2) • ((0,EuclideanSpace.single 2 1):Pair) := by
    apply Prod.ext
    · simp [lift]
    · exact E3.eq_sum_single _
  simp only [Pi.mul_apply,Pi.add_apply,cart,Cylinder.dir,u,map_smul,map_add,smul_eq_mul]

theorem jet (h : t.Jets n f) (i j k : ℕ) (l : i+j+k ≤ n) :
    t.ok (c.basis.jet f i j k) := by
  suffices p : ∀ (i j k d : ℕ), i+j+k+d ≤ n → t.Jets d (c.basis.jet f i j k) from
    (p i j k 0 l).base
  intro i j k d e
  induction i generalizing d with
  | succ i ih => exact (ih (d+1) (by omega)).dir c.sX
  | zero =>
    induction j generalizing d with
    | succ j ih => exact (ih (d+1) (by omega)).dir c.sY
    | zero =>
      induction k generalizing d with
      | succ k ih => exact (ih (d+1) (by omega)).dir c.sD
      | zero => exact h.trim (by omega)

end Jets
end Test
end
end QS.CoreZero.Cylinder.Patch
