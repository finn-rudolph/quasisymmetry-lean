module

public import QS.Proofs.CoreZeroGainTests
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Transfer the fitted estimates to vector contractions and to
the one-form defect · dΨ. -/

@[expose] public section

namespace QS.CoreZero.Cylinder.Patch

open Set Filter Topology Asymptotics CoreVariation Background

noncomputable section

variable {c : Patch} {n : ℕ} {u v : Spatial} {f : Field}

theorem lift_split (v : Spatial) (p : Pair) :
    lift v p = (v p 0) • ((0,EuclideanSpace.single 0 1):Pair) +
      (v p 1) • ((0,EuclideanSpace.single 1 1):Pair) +
      (v p 2) • ((0,EuclideanSpace.single 2 1):Pair) := by
  apply Prod.ext
  · simp [lift]
  · exact E3.eq_sum_single _

namespace Test

variable (t : c.Test)

def Vector (n : ℕ) (v : Spatial) := ∀ i, t.Jets n (fun p => v p i)

namespace Vector

variable {t}

theorem trim (h : t.Vector n v) {m} (e : m ≤ n) : t.Vector m v :=
  fun i => (h i).trim e

theorem dot (h : t.Vector n v) (s : c.Sm v) (w : c.Sm u) : t.Jets n (Cylinder.dot v u) := by
  have a (i) := (h i).mul (c.scoord w i)
  refine (((a 0).add (a 1)).add (a 2)).eq (c.sdot s w) ?_
  intro p _
  simp only [Pi.add_apply,Pi.mul_apply,Cylinder.dot,inner_eq_coords]
  ring

theorem along (h : t.Vector (n+1) v) (s : c.Sm v) (w : c.Sm u) :
    t.Vector n (dir (lift u) v) := by
  intro i
  exact ((h i).dir w).eq (c.scoord (c.basis.dir_smooth s (c.slift w)) _) fun _ hp =>
    fderiv_component (c.df s hp) _ _

theorem act (h : t.Vector n v) (s : c.Sm v) (w : c.Sm f) : t.Jets n (dir (lift v) f) := by
  have d (i) := (h i).mul (c.scart w i)
  refine (((d 0).add (d 1)).add (d 2)).eq (c.basis.dir_smooth w (c.slift s)) ?_
  intro p _
  simp only [Pi.add_apply,Pi.mul_apply,cart,dir,lift_split v p,map_smul,map_add,smul_eq_mul]
  ring

end Vector

end Test

namespace Travel

variable (a : c.Travel)

theorem defect_big (h : a.Fitted (n+1)) (i : Fin 3) :
    a.big.Jets n (c.defect * cart i c.ψ) := by
  let v : Spatial := fun _ => EuclideanSpace.single i 1
  have s : c.Sm v := contDiffOn_const
  have b : a.big.Vector (n+1) (delta c.b) := h
  have w := (b.along c.sdelta c.sB).dot (c.basis.dir_smooth c.sdelta (c.slift c.sB)) s
  have l := (b.along c.sdelta s).dot (c.basis.dir_smooth c.sdelta (c.slift s)) c.sB
  refine ((w.add l).mul (contDiffOn_const (c := (-1:ℝ)))).eq
    (c.sdefect.mul (c.scart c.sψ i)) ?_
  intro p hp
  change -1 * (inner ℝ (dir (lift c.B) (delta c.b) p) (v p) +
    inner ℝ (dir (lift v) (delta c.b) p) (c.B p)) = c.defect p * dir (lift v) c.ψ p
  rw [← c.sym_deriv _ _ hp,c.pair v hp]
  ring

end Travel
end
end QS.CoreZero.Cylinder.Patch
