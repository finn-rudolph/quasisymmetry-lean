module

public import QS.Proofs.FlatFrontierKernelSmooth
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Normalize the last four rows by the length of the fast pair of coefficients. At the join the
full and reduced rows coincide. -/

@[expose] public section

namespace QS.FrontierRows

open Set Filter Topology FlatCollar FrontierOrbit FrontierStrip FlatFixed

structure Leading (R : Kernel) (d : FlatCollar) (ε : ℝ) (s u : Plane → ℝ) : Prop where
  turns : SmoothPeriod ε d.L s
  axis : ∀ t, s (0,t) = onAxis d t * radialT d t
  first : ∀ y : Plane, y.1 ∈ Icc 0 ε → ∃ c : ℂ, ∀ v,
    R.row d true 1 (0,y) ⬝ᵥ v =
      (s y:ℂ)*v 1 + (u y:ℂ)*v 2 + c*v 4 + J d (d.base y)*I' d (d.base y)*v 5
  last : ∀ y : Plane, y.1 ∈ Icc 0 ε → ∀ v, op (R.A (0,y)) v 4 = 0 ∧ op (R.A (0,y)) v 5 = 0
  pivot : ∀ m v, R.C (0,0,m) ⬝ᵥ v = J d (center d m) * v 4
  join : ∀ m v, let x := center d m
    op (R.A (0,0,m)) v = ![(beta d x:ℂ)*v 1, v 3, (B d x:ℂ)*v 0, (J d x:ℂ)*v 2,0,0]

namespace Kernel

noncomputable section

def probe (p : Plane) : RowU := ![0,p.1,p.2,0,0,0]

def iterateRow (A : MatU) (p : Plane) : ℕ → RowU
  | 0 => probe p
  | i+1 => composeRow (iterateRow A p i) A

def normalized (R : Kernel) (d : FlatCollar) (y p : Plane) : Mat :=
  (op fun i => if i.val < 2 then R.row d true i.val (0,y)
    else iterateRow (R.A (0,y)) p (i.val-1)).toLinearMap

end

theorem iterate_step (A : MatU) (p : Plane) (i : ℕ) (v : Vec) :
    iterateRow A p (i+1) ⬝ᵥ v = iterateRow A p i ⬝ᵥ op A v := by
  rw [iterateRow,composeRow_apply]
  rfl

theorem probe_apply (p : Plane) (v : Vec) :
    probe p ⬝ᵥ v = (p.1:ℂ)*v 1 + (p.2:ℂ)*v 2 := by
  simp [probe,dotProduct,Fin.sum_univ_succ]

variable {R : Kernel} {d : FlatCollar} {ε : ℝ} {s u : Plane → ℝ}
  (h : Regular R d ε) (hl : Leading R d ε s u)

theorem normalized_apply (R : Kernel) (d : FlatCollar) (y p : Plane) (v : Vec) (i : Fin 6) :
    R.normalized d y p v i = if i.val < 2 then R.row d true i.val (0,y) ⬝ᵥ v
      else iterateRow (R.A (0,y)) p (i.val-1) ⬝ᵥ v := by
  unfold normalized
  split <;> rename_i hh
  · change (if i.val < 2 then R.row d true i.val (0,y) else iterateRow (R.A (0,y)) p (i.val-1)) ⬝ᵥ v = _
    rw [ite_eq_left hh]
  · change (if i.val < 2 then R.row d true i.val (0,y) else iterateRow (R.A (0,y)) p (i.val-1)) ⬝ᵥ v = _
    rw [ite_eq_right hh]

theorem row_step (R : Kernel) (d : FlatCollar) (y : Plane) (b : Bool) (i : ℕ) (v : Vec) :
    R.row d b (i+2) (0,y) ⬝ᵥ v =
      R.row d b (i+1) (0,y) ⬝ᵥ op (R.A (0,y)) v := by
  rw [row]
  simp only [zero_smul,add_zero,composeRow_apply]
  rfl

include hl

theorem iterate_eq {y : Plane} (hy : y.1 ∈ Icc 0 ε) {p : Plane} {a : ℝ}
    (hp : (s y,u y) = a • p) (v : Vec) (i : ℕ) :
    R.row d true (i+2) (0,y) ⬝ᵥ v = (a : ℂ) * (iterateRow (R.A (0,y)) p (i+1) ⬝ᵥ v) := by
  induction i generalizing v with
  | zero =>
    obtain ⟨c,hc⟩ := hl.first _ hy
    have h₁ : s y = a * p.1 := congrArg Prod.fst hp
    have h₂ : u y = a * p.2 := congrArg Prod.snd hp
    obtain ⟨hv,hw⟩ := hl.last _ hy v
    rw [row_step,iterate_step,iterateRow,probe_apply,hc,hv,hw,h₁,h₂]
    push_cast
    ring
  | succ i ih =>
    rw [row_step,iterate_step,ih]

theorem scaled {y : Plane} (hy : y.1 ∈ Icc 0 ε) :
    Scaled (s y) ((R.bundle d).top y) (R.normalized d y) := by
  let z := (s y,u y)
  have he : ∃ p : Plane, ‖p‖ = 1 ∧ z = ‖z‖ • p := by
    by_cases hz : z = 0
    · exact ⟨(1,0),by simp [Prod.norm_def],by simp [hz]⟩
    exact ⟨‖z‖⁻¹ • z,by rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)],
      (smul_inv_smul₀ (norm_ne_zero_iff.mpr hz) z).symm⟩
  obtain ⟨p,hp,hz⟩ := he
  refine ⟨p,hp,‖z‖,by simpa only [Real.norm_eq_abs] using norm_fst_le z,fun v i => ?_⟩
  change R.row d true i.val (0,y) ⬝ᵥ v = _
  rw [normalized_apply]
  split
  · rfl
  · rename_i hi
    have hh := iterate_eq hl hy hz v (i.val-2)
    rwa [show i.val - 2 + 2 = i.val by omega,show i.val - 2 + 1 = i.val - 1 by omega] at hh

omit hl in
include h in
theorem same (m : ℝ) (i : ℕ) : R.row d false i (0,0,m) = R.row d true i (0,0,m) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    cases i with
    | zero => simp [row,h.zero]
    | succ i => rw [row,row]; simp only [zero_smul,add_zero,ih]

end Kernel

end QS.FrontierRows
