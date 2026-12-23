module

public import QS.Proofs.SliceDriftSmooth
public import QS.Defs.PhysicalRankOneRows
import QS.Lib.RankDiskReconstructComp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Pullback of the base functions to the smooth chart ring.
The pressure and pairing are only smooth from the right at zero. -/

@[expose] public section

namespace QS.SliceDrift.Chart

open Filter Topology Set RankOne
open scoped ContDiff

noncomputable section

variable {d : Disk} {U : Set E3} {B : E3 → E3} {p : E3 → ℝ}

abbrev D (d : Disk) := delta d (1,0,0)
abbrev F (d : Disk) := delta d (0,1,0)
abbrev T (d : Disk) := delta d (0,0,1)

def scalar (d : Disk) (r : ℝ) : Fn d := algebraMap ℝ (Fn d) r

theorem eval_scalar (x : d.domain) (r : ℝ) : eval x (scalar d r) = r := (eval x).commutes r

theorem delta_scalar (v : Space) (r : ℝ) : delta d v (scalar d r) = 0 := by
  apply ext
  intro x
  rw [eval_delta_of (f := fun _ => r) (fun _ => eval_scalar _ r),fderiv_const_apply,
    zero_apply,map_zero]

def baseFn (d : Disk) (f : ℝ × ℝ → ℝ) : Fn d := by
  classical
  exact if hf : ContDiffOn ℝ ∞ f d.base then
    lift d (fun x => f x.2) (hf.comp (by fun_prop) fun _ hx => hx.2)
      (fun x _ => by simp [shift,show ((0 : ℝ),(0 : ℝ)) = (0 : ℝ × ℝ) from rfl])
  else 0

theorem eval_base {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.base) (x : d.domain) :
    eval x (baseFn d f) = f x.val.2 := by
  rw [baseFn,dite_eq_left hf]
  rfl

theorem eval_delta_base {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f d.base) (v : Space) (x : d.domain) :
    eval x (delta d v (baseFn d f)) = fderiv ℝ f x.val.2 v.2 := by
  have h : DifferentiableAt ℝ f x.val.2 :=
    (hf.contDiffAt ((base_open d).mem_nhds x.property.2)).differentiableAt (by simp)
  rw [eval_delta_of (f := f ∘ Prod.snd) (eval_base hf),
    fderiv_comp x.val h differentiableAt_snd]
  rw [fderiv_snd]; rfl

theorem D_base (d : Disk) (f : ℝ × ℝ → ℝ) : D d (baseFn d f) = 0 := by
  by_cases hf : ContDiffOn ℝ ∞ f d.base
  · apply ext
    intro x
    rw [eval_delta_base hf]
    exact (map_zero (fderiv ℝ f x.val.2)).trans (map_zero _).symm
  · rw [baseFn,dite_eq_right hf,map_zero]

def prof (d : Disk) (f : ℝ → ℝ) : Fn d := baseFn d (fun z => f (d.H z))

def x (d : Disk) : Fn d := baseFn d Prod.fst
def t (d : Disk) : Fn d := baseFn d Prod.snd
def H (d : Disk) : Fn d := baseFn d d.H
def b (d : Disk) : Fn d := F d (H d)
def u (d : Disk) : Fn d := T d (H d)
def h (d : Disk) : Fn d := F d (b d)
def q (d : Disk) : Fn d := baseFn d d.q
def Λ (d : Disk) : Fn d := baseFn d d.Λ
def lam (d : Disk) : Fn d := -(t d) * Λ d
def g (d : Disk) : Fn d := q d - lam d * u d
def X (d : Disk) : Diff (Fn d) := F d - lam d • D d

theorem X_apply (a : Fn d) : X d a = F d a - lam d * D d a := rfl

theorem eval_x (l : d.domain) : eval l (x d) = l.val.2.1 :=
  eval_base (f := Prod.fst) (by fun_prop) l

theorem eval_t (l : d.domain) : eval l (t d) = l.val.2.2 :=
  eval_base (f := Prod.snd) (by fun_prop) l

theorem delta_x (d : Disk) (v : Space) : delta d v (x d) = scalar d v.2.1 := by
  apply ext
  intro l
  rw [x,eval_delta_base (f := Prod.fst) (by fun_prop),eval_scalar]
  rw [fderiv_fst]; rfl

theorem Tt (d : Disk) : T d (t d) = 1 := by
  apply ext
  intro l
  rw [t,eval_delta_base (f := Prod.snd) (by fun_prop),map_one]
  rw [fderiv_snd]; rfl

theorem Dlam (d : Disk) : D d (lam d) = 0 := by
  rw [lam,dmul,map_neg,t,Λ,D_base,D_base]; ring

theorem XD (a : Fn d) : X d (D d a) = D d (X d a) := by
  rw [X_apply,X_apply,map_sub,dmul,Dlam,zero_mul,zero_add]
  exact congrArg (fun z => z - lam d * D d (D d a)) (commute _ _ a)

theorem Dconst {a : Fn d} (ha : D d a = 0) (v : Space) : D d (delta d v a) = 0 := by
  rw [D,commute,show delta d (1,0,0) a = 0 from ha,map_zero]

theorem DH (d : Disk) : D d (H d) = 0 := D_base _ _
theorem Db (d : Disk) : D d (b d) = 0 := Dconst (DH d) _
theorem Du (d : Disk) : D d (u d) = 0 := Dconst (DH d) _
theorem Dh (d : Disk) : D d (h d) = 0 := Dconst (Db d) _

theorem Xb (d : Disk) : X d (b d) = h d := by rw [X_apply,Db,mul_zero,sub_zero]; rfl
theorem Xu (d : Disk) : X d (u d) = T d (b d) := by
  rw [X_apply,Du,mul_zero,sub_zero]
  exact commute _ _ _

variable (hd : IsStrengthDisk U B p d)
include hd

theorem eval_H (l : d.domain) : eval l (H d) = d.H l.val.2 := eval_base hd.H_smooth _
theorem eval_b (l : d.domain) : eval l (b d) = d.Hx l.val.2 := eval_delta_base hd.H_smooth _ _
theorem eval_u (l : d.domain) : eval l (u d) = d.Hy l.val.2 := eval_delta_base hd.H_smooth _ _

theorem comp_smooth {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 d.δ)) :
    ContDiffOn ℝ ∞ (fun z => f (d.H z)) d.base := hf.comp hd.H_smooth hd.H_range

theorem eval_prof {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 d.δ)) (l : d.domain) :
    eval l (prof d f) = f (d.H l.val.2) := eval_base (comp_smooth hd hf) l

theorem delta_prof {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 d.δ)) (v : Space) :
    delta d v (prof d f) = prof d (BoozerDisk.slope f) * delta d v (H d) := by
  apply ext
  intro l
  rw [map_mul,eval_prof hd (RankDisk.slope_smooth hf),prof,H,
    eval_delta_base (comp_smooth hd hf),eval_delta_base hd.H_smooth]
  exact RankDisk.fderiv_comp_slope hf (base_open d) hd.H_smooth hd.H_range l.property.2 _

theorem normalized : prof d d.a * q d =
    1 - Λ d * (x d * b d + t d * u d) := by
  apply ext
  intro l
  simp only [q,Λ,map_mul,map_sub,map_one,map_add,eval_prof hd hd.pairing_smooth,
    eval_base hd.speed_smooth,eval_base hd.lambda_smooth,eval_x,eval_t,eval_b hd,eval_u hd]
  rw [hd.normalized _ l.property.2]
  have hz : l.val.2 = l.val.2.1 • ((1,0) : ℝ × ℝ) + l.val.2.2 • ((0,1) : ℝ × ℝ) := by
    ext <;> simp
  have he := congrArg (fderiv ℝ d.H l.val.2) hz
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [he]
  rfl

theorem normG : prof d d.a * g d =
    1 - Λ d * x d * b d + lam d * (1 - prof d d.a)*u d := by
  unfold g
  rw [mul_sub,normalized hd]
  unfold lam
  ring

end

end QS.SliceDrift.Chart
