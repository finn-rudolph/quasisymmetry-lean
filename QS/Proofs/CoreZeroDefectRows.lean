module

public import QS.Proofs.CoreZeroGenerated
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import QS.Lib.FrenetCross
import QS.Lib.Vector3
import QS.Proofs.AngularDefectFlow
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The full spatial defect estimates give all angular strain errors, including on any orbit where
the primitive has zero differential. -/

@[expose] public section

namespace QS.CoreZero.Cylinder

open scoped ContDiff
open Set Filter Topology Asymptotics

noncomputable section

open CoreVariation Background


theorem pds_le {f : E3 → ℝ} {V : Set E3} (op : IsOpen V)
    (s : ContDiffOn ℝ ∞ f V) (l : List (Fin 3)) {x : E3} (h : x ∈ V) :
    |pds l f x| ≤ ‖iteratedFDeriv ℝ l.length f x‖ := by
  have eq (n : ℕ) (k : Fin n → Fin 3) (x : E3) (hx : x ∈ V) :
      pds (List.ofFn k) f x =
        iteratedFDeriv ℝ n f x (fun j => EuclideanSpace.single (k j) 1) := by
    induction n generalizing x with
    | zero => simp [pds_nil,iteratedFDeriv_zero_apply]
    | succ n ih =>
      let v := fun j : Fin (n+1) => (EuclideanSpace.single (k j) 1 : E3)
      have a : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
        ((s.contDiffAt (op.mem_nhds hx)).iteratedFDeriv_right (m := 1) (i := n)
          (by simp)).differentiableAt (by simp)
      have e : pds (List.ofFn (Fin.tail k)) f =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ n f y (Fin.tail v)) := by
        filter_upwards [op.mem_nhds hx] with y hy using ih _ _ hy
      rw [List.ofFn_succ,pds_cons,a.iteratedFDeriv_succ_apply_left' (m := v)]
      exact DFunLike.congr_fun e.fderiv_eq _
  have e := eq _ l.get x h
  rw [List.ofFn_get] at e
  rw [e,← Real.norm_eq_abs]
  simpa using (iteratedFDeriv ℝ l.length f x).le_opNorm
    (fun j => EuclideanSpace.single (l.get j) 1)

namespace Patch

variable (c : Patch) {M n : ℕ}

theorem defect_bound (a : c.m.Challenge c.b M n) (l : List (Fin 3)) :
    (cartList l c.defect ∘ a.track.point) =O[sweep] (a.S^n) := by
  obtain ⟨V,op,sub,_,C,cp,b⟩ := (c.hw.singular _ a.onCore).1 l.length n
  have ev : ∀ᶠ u in sweep, (a.track.point u).2 ∈ V :=
    (pair_mem a.onCore a.conv (isOpen_univ.prod op)
      (fun t _ => ⟨trivial,sub (mem_range_self t)⟩)).mono fun _ h => h.2
  apply IsBigO.of_bound C
  filter_upwards [ev,a.track.mem] with u hu hp
  let x := (a.track.point u).2
  have e := (le_add_of_nonneg_right (norm_nonneg _)).trans (b x hu)
  have d : ‖fderiv ℝ c.b.Ψ x‖ ≤ a.S u :=
    le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ c.b.Ψ) x))
  rw [Function.comp_apply,c.frozen_carts c.sdefect l hp,Pi.pow_apply,
    Real.norm_of_nonneg (pow_nonneg (a.sn u) _),Real.norm_eq_abs]
  exact (pds_le c.b.fill.equilibrium.isOpen c.hw.identity.defect_smooth l hp.1.2.1).trans
    (e.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) d n) cp.le))

theorem row_bound (a : c.m.Challenge c.b M n) {v : Spatial} (sv : c.Sm v)
    {f : Field} (e : EqOn f (c.multiplier v * c.defect) c.U) :
    a.track.Order f (M+2) (a.S^n) := by
  have h : c.Generated c.defect (c.multiplier v * c.defect) :=
    .mul (c.smultr sv) (.seed [])
  intro i j k _
  refine ((h.jet c.sdefect i j k).big a.near (c.defect_bound a)).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [a.track.mem] with u hu
  exact (c.basis.jet_eq e i j k hu).symm

theorem errors : c.chart.Errors := by
  intro M n _ a
  exact ⟨c.row_bound a c.sX c.rowF,c.row_bound a c.sY c.rowG,c.row_bound a c.sD c.rowE⟩

end Patch

end

end QS.CoreZero.Cylinder
