module

public import QS.Proofs.CoreZeroTraceRows
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The longitudinal derivative costs no order, because TΨ=0. In particular both shear and current
and their T derivatives are O(s). This step does not use the amplitude equation. -/

@[expose] public section

namespace QS.CoreZero.Frame

open Set Filter Topology Asymptotics Background
open scoped ContDiff

noncomputable section

variable (c : Frame)

structure Along (f : RF) : Prop where
  smooth : c.Smooth f
  size : c.Small f
  deriv : c.Small (D c.T f)

variable {f k : RF} {X Y : VF} {g : Scalar}

theorem low_prim (hx : c.Smooth X) : c.Low 1 (D X c.b.Ψ) := by
  refine Low.of_step c.hc.bounded (c.dir c.sΨ hx) (c.small_prim X hx) ?_
  intro Y hy
  have h := c.dir (c.dir c.sΨ hx) hy
  exact ⟨h, c.small_twice Y hy hx, c.bound (c.dir h c.sL)⟩

theorem flux_one : c.Flux 1 := ⟨c.hc.bounded, c.low_prim c.sN, c.low_prim c.sL⟩

theorem T_prim (hx : c.Smooth X) :
    EqOn (D c.T (D X c.b.Ψ)) (D (bracket c.T X) c.b.Ψ) c.patch := by
  intro x hy
  have he : EqOn (D c.T c.b.Ψ) (fun _ => 0) c.patch := fun _ hz => c.t_eq hz
  have h := c.commute c.sT hx c.sΨ hy
  have z : D X (fun _ => (0 : ℝ)) x = 0 := by simp [D]
  rw [c.d_eq X he hy, z, sub_zero] at h
  exact h

theorem T_twice (hx : c.Smooth X) (hy : c.Smooth Y) :
    c.Along (D X (D Y c.b.Ψ)) := by
  refine ⟨c.dir (c.dir c.sΨ hy) hx, c.small_twice X hx hy, ?_⟩
  have h := c.small_twice X hx (c.sBracket c.sT hy)
  have k := c.small_twice _ (c.sBracket c.sT hx) hy
  refine (h.add k).congr fun x hz => ?_
  rw [Pi.add_apply, ← c.d_eq X (c.T_prim hy) hz]
  exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (c.commute c.sT hx (c.dir c.sΨ hy) hz)).symm

variable {c}

theorem Low.along (h : c.Low g f) : c.Along f :=
  ⟨h.smooth, h.size, (h.step c.T c.sT).size⟩

theorem Low.up (h : c.Low 1 f) (hs : c.s =O[atTop] g) : c.Band g f :=
  ⟨h.smooth, h.size, (show c.test (D c.L f) =O[atTop] c.s from (h.step c.L c.sL).size).trans hs⟩

theorem Along.congr (h : c.Along f) (e : EqOn f k c.patch) : c.Along k :=
  ⟨h.smooth.congr e.symm, h.size.congr e, h.deriv.congr fun _ hy => c.d_eq c.T e hy⟩

theorem Along.add (h : c.Along f) (d : c.Along k) : c.Along (f + k) :=
  ⟨h.smooth.add d.smooth, h.size.add d.size, (h.deriv.add d.deriv).congr
    fun _ hz => (c.d_add c.T h.smooth d.smooth hz).symm⟩

theorem Along.sub (h : c.Along f) (d : c.Along k) : c.Along (f - k) :=
  ⟨h.smooth.sub d.smooth, h.size.sub d.size, (h.deriv.sub d.deriv).congr
    fun _ hz => (c.d_sub c.T h.smooth d.smooth hz).symm⟩

theorem Along.left (h : c.Along f) (hk : c.Smooth k) : c.Along (k * f) := by
  refine ⟨hk.mul h.smooth, c.prod_bound (g := c.s) hk h.size, ?_⟩
  have a : c.Small (k * D c.T f) := c.prod_bound (g := c.s) hk h.deriv
  have d : c.Small (D c.T k * f) := c.prod_bound (g := c.s) (c.dir hk c.sT) h.size
  exact (a.add d).congr fun _ hy => (c.d_mul c.T hk h.smooth hy).symm

theorem Along.divide (h : c.Along (k * f)) (hk : c.Smooth k) (hn : ∀ x ∈ c.patch, k x ≠ 0) :
    c.Along f := by
  refine (h.left (hk.inv hn)).congr ?_
  intro x hx
  simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_left₀ (hn _ hx)]

variable (c)

theorem along_R : c.Along c.rePart := by
  apply Along.divide (k := c.height) _ c.sHeight (fun _ hx => c.height_ne hx)
  refine ((c.flux_one.errR.along.sub (c.T_twice c.sL c.sN)).sub
    (c.T_twice c.sN c.sL)).congr ?_
  intro x hx
  change c.errR x - D c.L c.u x - D c.N c.v x = c.hR x
  rw [← c.rowR hx, add_sub_cancel_right, add_sub_cancel_right]

theorem along_I : c.Along c.imPart := by
  apply Along.divide (k := c.height) _ c.sHeight (fun _ hx => c.height_ne hx)
  refine ((c.flux_one.errI.along.sub (c.T_twice c.sL c.sL)).add
    (c.T_twice c.sN c.sN)).congr ?_
  intro x hx
  change c.errI x - D c.L c.v x + D c.N c.u x = c.hI x
  rw [← c.rowI hx, add_sub_cancel_right, sub_add_cancel]

theorem along_J : c.Along c.J := by
  apply Along.divide (k := c.A) _ c.sA (fun _ hx => c.A_ne hx)
  refine ((c.flux_one.errJ.along.add (c.T_twice c.sL c.sL)).add
    (c.T_twice c.sN c.sN)).congr ?_
  intro x hx
  change c.errJ x + D c.L c.v x + D c.N c.u x = c.hJ x
  rw [← c.rowJ hx, sub_add_cancel, sub_add_cancel]

variable {c}

theorem Along.all (h : c.Along f) (hs : c.s =O[atTop] g)
    (hn : c.test (D c.N f) =O[atTop] g) (hl : c.test (D c.L f) =O[atTop] g)
    (hx : c.Smooth X) : c.test (D X f) =O[atTop] g := by
  have eq : EqOn (D X f)
      (dot X c.T * D c.T f + dot X c.N * D c.N f + dot X c.L * D c.L f) c.patch :=
    fun _ hy => c.proj hy X f
  rw [c.test_eq eq]
  exact (((c.prod_bound (c.prod hx c.sT) (g := c.s) h.deriv).trans hs).add
    (c.prod_bound (c.prod hx c.sN) hn)).add (c.prod_bound (c.prod hx c.sL) hl)

end

end QS.CoreZero.Frame
