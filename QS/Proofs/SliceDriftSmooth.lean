module

public import QS.Proofs.SliceDriftBalance
public import QS.Defs.RankOneDisk
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.Ring

/-! The differential ring of periodic smooth functions on a strength
chart. See also `PressureRowModelRing`. All derivatives are taken
on the open chart before restriction to x = 0. -/

@[expose] public section

namespace QS.SliceDrift

open Filter Topology Set RankOne
open scoped ContDiff

noncomputable section

abbrev Space := ℝ × ℝ × ℝ

namespace Chart

variable {d : Disk}

theorem base_open (d : Disk) : IsOpen d.base :=
  isOpen_lt (by fun_prop : Continuous (fun z : ℝ × ℝ => z.1 ^ 2 + z.2 ^ 2)) continuous_const

theorem dom_open (d : Disk) : IsOpen d.domain := isOpen_univ.prod (base_open d)

def extend (d : Disk) (a : d.domain → ℝ) : Space → ℝ := by
  classical
  exact fun x => if h : x ∈ d.domain then a ⟨x,h⟩ else 0

theorem ext_val (a : d.domain → ℝ) (x : d.domain) : extend d a x = a x := by
  simp [extend, x.property]

theorem ext_add (a b : d.domain → ℝ) : extend d (a+b) = extend d a + extend d b := by
  funext x
  by_cases hx : x ∈ d.domain <;> simp [extend, hx]

theorem ext_mul (a b : d.domain → ℝ) : extend d (a*b) = extend d a * extend d b := by
  funext x
  by_cases hx : x ∈ d.domain <;> simp [extend, hx]

theorem ext_smul (a : d.domain → ℝ) (r : ℝ) : extend d (r • a) = r • extend d a := by
  funext x
  by_cases hx : x ∈ d.domain <;> simp [extend, hx]

def shift (d : Disk) : Space := (d.period,0,0)

theorem shift_mem (d : Disk) (x : Space) : x + shift d ∈ d.domain ↔ x ∈ d.domain := by
  simp [Disk.domain, shift, show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl]

theorem ext_per {f : Space → ℝ} (hf : ∀ x ∈ d.domain, f (x + shift d) = f x) :
    Function.Periodic (extend d (fun x : d.domain => f x)) (shift d) := by
  intro x
  by_cases hx : x ∈ d.domain
  · simp [extend, (shift_mem d x).mpr hx, hx, hf x hx]
  · simp [extend, mt (shift_mem d x).mp hx, hx]

def ringOf (d : Disk) : Subalgebra ℝ (d.domain → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ (extend d f) d.domain ∧ Function.Periodic (extend d f) (shift d)}
  mul_mem' := by
    rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
    simp only [mem_ofPred_eq, ext_mul]
    exact ⟨ha.mul hb,pa.mul pb⟩
  add_mem' := by
    rintro a b ⟨ha,pa⟩ ⟨hb,pb⟩
    simp only [mem_ofPred_eq, ext_add]
    exact ⟨ha.add hb,pa.add pb⟩
  algebraMap_mem' r := by
    refine ⟨(contDiffOn_const (c := r)).congr ?_, ext_per (f := fun _ => r) (fun _ _ => rfl)⟩
    intro x hx
    exact ext_val _ ⟨x,hx⟩

abbrev Fn (d : Disk) := ↥(ringOf d)

abbrev rep (a : Fn d) : Space → ℝ := extend d a.val

def eval (x : d.domain) : Fn d →ₐ[ℝ] ℝ :=
  (Pi.evalAlgHom ℝ (fun _ : d.domain => ℝ) x).comp (ringOf d).val

theorem rep_eval (a : Fn d) (x : d.domain) : rep a x = eval x a := ext_val _ _

theorem ext {a b : Fn d} (h : ∀ x : d.domain, eval x a = eval x b) : a = b :=
  Subtype.ext (funext h)

theorem smooth (a : Fn d) : ContDiffOn ℝ ∞ (rep a) d.domain := a.2.1

theorem periodic (a : Fn d) : Function.Periodic (rep a) (shift d) := a.2.2

theorem smoothAt (a : Fn d) (x : d.domain) : ContDiffAt ℝ ∞ (rep a) x :=
  (smooth a).contDiffAt ((dom_open d).mem_nhds x.property)

theorem diffAt (a : Fn d) (x : d.domain) : DifferentiableAt ℝ (rep a) x :=
  (smoothAt a x).differentiableAt (by simp)

def lift (d : Disk) (f : Space → ℝ) (hf : ContDiffOn ℝ ∞ f d.domain)
    (hp : ∀ x ∈ d.domain, f (x + shift d) = f x) : Fn d :=
  ⟨fun x => f x, hf.congr (fun x hx => ext_val _ ⟨x,hx⟩), ext_per hp⟩

theorem eval_lift {f : Space → ℝ} {hf hp} (x : d.domain) : eval x (lift d f hf hp) = f x := rfl

theorem rep_eq {a : Fn d} {f : Space → ℝ} (h : ∀ x : d.domain, eval x a = f x)
    (x : d.domain) : rep a =ᶠ[𝓝 (x : Space)] f := by
  filter_upwards [(dom_open d).mem_nhds x.property] with y hy
  exact (rep_eval a ⟨y,hy⟩).trans (h _)

def deltaLin (d : Disk) (v : Space) : Fn d →ₗ[ℝ] Fn d where
  toFun a := lift d (fun x => fderiv ℝ (rep a) x v)
    (((smooth a).fderiv_of_isOpen (dom_open d) (by simp)).clm_apply contDiffOn_const)
    (fun x _ => by
      rw [← fderiv_comp_add_right]
      have h : (fun y => rep a (y + shift d)) = rep a := funext (periodic a)
      rw [h])
  map_add' a b := by
    apply ext
    intro x
    change fderiv ℝ (extend d (a.val + b.val)) x v =
      fderiv ℝ (rep a) x v + fderiv ℝ (rep b) x v
    rw [ext_add, fderiv_add (diffAt a x) (diffAt b x)]
    rfl
  map_smul' r a := by
    apply ext
    intro x
    change fderiv ℝ (extend d (r • a.val)) x v = r • fderiv ℝ (rep a) x v
    rw [ext_smul, fderiv_const_smul (diffAt a x)]
    rfl

theorem deltaLin_mul (d : Disk) (v : Space) (a b : Fn d) :
    deltaLin d v (a*b) = a • deltaLin d v b + b • deltaLin d v a := by
  apply ext
  intro x
  change fderiv ℝ (extend d (a.val*b.val)) x v =
    eval x a * fderiv ℝ (rep b) x v + eval x b * fderiv ℝ (rep a) x v
  rw [ext_mul, fderiv_mul (diffAt a x) (diffAt b x), ← rep_eval, ← rep_eval]
  simp only [add_apply, smul_apply, smul_eq_mul]

def delta (d : Disk) (v : Space) : Diff (Fn d) :=
  (Derivation.mk' (deltaLin d v) (deltaLin_mul d v)).restrictScalars ℤ

theorem eval_delta (a : Fn d) (v : Space) (x : d.domain) :
    eval x (delta d v a) = fderiv ℝ (rep a) x v := rfl

theorem eval_delta_of {a : Fn d} {f : Space → ℝ} (h : ∀ x : d.domain, eval x a = f x)
    (v : Space) (x : d.domain) : eval x (delta d v a) = fderiv ℝ f x v := by
  rw [eval_delta, (rep_eq h x).fderiv_eq]

theorem commute (v w : Space) (a : Fn d) :
    delta d v (delta d w a) = delta d w (delta d v a) := by
  apply ext
  intro x
  rw [eval_delta_of (f := fun y => fderiv ℝ (rep a) y w) (eval_delta a w),
      eval_delta_of (f := fun y => fderiv ℝ (rep a) y v) (eval_delta a v)]
  have ha := smoothAt a x
  have h := (ha.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [fderiv_clm_apply h (differentiableAt_const _), fderiv_clm_apply h (differentiableAt_const _)]
  simpa using (ha.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])) v w

end Chart

end

end QS.SliceDrift
