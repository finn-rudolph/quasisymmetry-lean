module

public import QS.Defs.Space
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Spatial vanishing on a C¹ sheet. An extra transport derivative gives an extra spatial
derivative on a transversal, at arbitrary order. This only differentiates along the sheet
once. The same elementary calculus applies to scalar, vector and linear map valued fields. -/

@[expose] public section

namespace QS.CoreZero

open Filter Set Topology
open scoped ContDiff

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def partD (v : E3) (f : E3 → E) (x : E3) := fderiv ℝ f x v

def transport (B : E3 → E3) (f : E3 → E) (x : E3) := fderiv ℝ f x (B x)

/-- All ordered derivatives through order n vanish on S. -/
def Van (S : Set E3) : ℕ → (E3 → E) → Prop
  | 0, f => ∀ x ∈ S, f x = 0
  | n + 1, f => (∀ x ∈ S, f x = 0) ∧ ∀ v : E3, Van S n (partD v f)

variable {S U : Set E3} {n : ℕ} {f g : E3 → E} {M : E3 → E →L[ℝ] F}

theorem smooth_part (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (v : E3) :
    ContDiffOn ℝ ∞ (partD v f) U :=
  (hf.fderiv_of_isOpen op (by simp)).clm_apply contDiffOn_const

theorem smooth_transport {B : E3 → E3} (op : IsOpen U) (hb : ContDiffOn ℝ ∞ B U)
    (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (transport B f) U :=
  (hf.fderiv_of_isOpen op (by simp)).clm_apply hb

theorem dif (op : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ f x := (hf.contDiffAt (op.mem_nhds hx)).differentiableAt (by simp)

namespace Van

theorem value (h : Van S n f) : ∀ x ∈ S, f x = 0 := by
  cases n with
  | zero => exact h
  | succ => exact h.1

theorem lower (h : Van S (n + 1) f) : Van S n f := by
  induction n generalizing f with
  | zero => exact h.1
  | succ n ih => exact ⟨h.1, fun v => ih (h.2 v)⟩

theorem congr (h : Van S n f) (op : IsOpen U) (sub : S ⊆ U) (eq : EqOn f g U) :
    Van S n g := by
  induction n generalizing f g with
  | zero =>
    exact fun x hx => (eq (sub hx)).symm.trans (h x hx)
  | succ n ih =>
    refine ⟨fun x hx => (eq (sub hx)).symm.trans (h.1 x hx), fun v => ih (h.2 v) ?_⟩
    intro x hx
    have ee : f =ᶠ[𝓝 x] g := by
      filter_upwards [op.mem_nhds hx] with y hy
      exact eq hy
    exact DFunLike.congr_fun ee.fderiv_eq v

theorem add (op : IsOpen U) (inc : S ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (a : Van S n f) (b : Van S n g) :
    Van S n (fun x => f x + g x) := by
  induction n generalizing f g with
  | zero => exact fun x hx => by simp only [a.value x hx, b.value x hx, add_zero]
  | succ n ih =>
    refine ⟨fun x hx => by simp only [a.value x hx, b.value x hx, add_zero], fun v => ?_⟩
    refine (ih (smooth_part op hf v) (smooth_part op hg v) (a.2 v) (b.2 v)).congr op inc ?_
    intro x hx
    simp only [partD, fderiv_fun_add (dif op hf hx) (dif op hg hx), add_apply]

theorem sub (op : IsOpen U) (inc : S ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (hg : ContDiffOn ℝ ∞ g U) (a : Van S n f) (b : Van S n g) :
    Van S n (fun x => f x - g x) := by
  induction n generalizing f g with
  | zero => exact fun x hx => by simp only [a.value x hx, b.value x hx, sub_zero]
  | succ n ih =>
    refine ⟨fun x hx => by simp only [a.value x hx, b.value x hx, sub_zero], fun v => ?_⟩
    refine (ih (smooth_part op hf v) (smooth_part op hg v) (a.2 v) (b.2 v)).congr op inc ?_
    intro x hx
    simp only [partD, fderiv_fun_sub (dif op hf hx) (dif op hg hx), sub_apply]

theorem apply (op : IsOpen U) (inc : S ⊆ U) (hM : ContDiffOn ℝ ∞ M U)
    (hf : ContDiffOn ℝ ∞ f U) (a : Van S n f) : Van S n (fun x => M x (f x)) := by
  induction n generalizing M f with
  | zero => exact fun x hx => by simp only [a.value x hx, map_zero]
  | succ n ih =>
    refine ⟨fun x hx => by simp only [a.value x hx, map_zero], fun v => ?_⟩
    have t := add op inc (hM.clm_apply (smooth_part op hf v))
      ((smooth_part op hM v).clm_apply hf) (ih hM (smooth_part op hf v) (a.2 v))
      (ih (smooth_part op hM v) hf a.lower)
    refine t.congr op inc ?_
    intro x hx
    simp only [partD, fderiv_clm_apply (dif op hM hx) (dif op hf hx), add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

theorem ext (op : IsOpen U) (inc : S ⊆ U) (hM : ContDiffOn ℝ ∞ M U)
    (h : ∀ v, Van S n (fun x => M x v)) : Van S n M := by
  induction n generalizing M with
  | zero => exact fun x hx => ContinuousLinearMap.ext fun v => (h v).value x hx
  | succ n ih =>
    refine ⟨fun x hx => ContinuousLinearMap.ext fun v => (h v).value x hx, fun v => ?_⟩
    have hh : ∀ w, Van S n (fun x => partD v M x w) := by
      intro w
      refine ((h w).2 v).congr op inc ?_
      intro x hx
      simp [partD, fderiv_clm_apply (dif op hM hx) (differentiableAt_const w)]
    exact ih (smooth_part op hM v) hh

theorem grad (op : IsOpen U) (inc : S ⊆ U) (hf : ContDiffOn ℝ ∞ f U)
    (a : Van S (n+1) f) : Van S n (fderiv ℝ f) :=
  ext op inc (hf.fderiv_of_isOpen op (by simp)) a.2

theorem left (op : IsOpen U) (inc : S ⊆ U) (hM : ContDiffOn ℝ ∞ M U)
    (hf : ContDiffOn ℝ ∞ f U) (a : Van S n M) : Van S n (fun x => M x (f x)) := by
  induction n generalizing M f with
  | zero => exact fun x hx => by simp only [a.value x hx, zero_apply]
  | succ n ih =>
    refine ⟨fun x hx => by simp only [a.value x hx, zero_apply], fun v => ?_⟩
    have t := add op inc (hM.clm_apply (smooth_part op hf v))
      ((smooth_part op hM v).clm_apply hf) (ih hM (smooth_part op hf v) a.lower)
      (ih (smooth_part op hM v) hf (a.2 v))
    refine t.congr op inc ?_
    intro x hx
    simp only [partD, fderiv_clm_apply (dif op hM hx) (dif op hf hx), add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]

theorem moved {B : E3 → E3} (op : IsOpen U) (inc : S ⊆ U) (hb : ContDiffOn ℝ ∞ B U)
    (hf : ContDiffOn ℝ ∞ f U) (a : Van S (n+1) f) : Van S n (transport B f) := by
  have hd := grad op inc hf a
  exact left op inc (hf.fderiv_of_isOpen op (by simp)) hb hd

theorem smul {c : E3 → ℝ} (op : IsOpen U) (inc : S ⊆ U)
    (hc : ContDiffOn ℝ ∞ c U) (hf : ContDiffOn ℝ ∞ f U) (a : Van S n c) :
    Van S n (fun x => c x • f x) := by
  induction n generalizing c f with
  | zero => exact fun x hx => by simp only [a.value x hx, zero_smul]
  | succ n ih =>
    refine ⟨fun x hx => by simp only [a.value x hx, zero_smul], fun v => ?_⟩
    have h := add op inc (hc.smul (smooth_part op hf v)) ((smooth_part op hc v).smul hf)
      (ih hc (smooth_part op hf v) a.lower) (ih (smooth_part op hc v) hf (a.2 v))
    refine h.congr op inc ?_
    intro x hx
    change c x • partD v f x + partD v c x • f x = partD v (fun y => c y • f y) x
    simp only [partD, fderiv_fun_smul (dif op hc hx) (dif op hf hx), add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply]

theorem with_direction {B : E3 → E3} (op : IsOpen U) (inc : S ⊆ U)
    (hb : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U) (a : Van S n B) :
    Van S n (transport B f) :=
  apply op inc (hf.fderiv_of_isOpen op (by simp)) hb a

end Van

/-- One derivative of a function on S in two independent sheet
directions, together with its magnetic derivative, detects a full
derivative. Only used with E scalar or E3. -/
def Transversal (S : Set E3) (B : E3 → E3) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E3 → E),
    (∀ x ∈ S, f x = 0) → ∀ x ∈ S, DifferentiableAt ℝ f x →
    transport B f x = 0 → fderiv ℝ f x = 0

/-- Constant-direction commutator with transport. -/
theorem commutator {B : E3 → E3} {x : E3} (hb : DifferentiableAt ℝ B x)
    (hf : ContDiffAt ℝ ∞ f x) (v : E3) :
    partD v (transport B f) x - transport (partD v B) f x = transport B (partD v f) x := by
  have hd := (hf.fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  unfold partD transport
  simp [fderiv_clm_apply hd hb, fderiv_clm_apply hd (differentiableAt_const v),
    hf.isSymmSndFDerivAt (by simp) v (B x)]

theorem Van.extend {B : E3 → E3} (op : IsOpen U) (inc : S ⊆ U) (tr : Transversal S B)
    (hb : ContDiffOn ℝ ∞ B U) (hf : ContDiffOn ℝ ∞ f U) (a : Van S n f)
    (t : Van S n (transport B f)) : Van S (n+1) f := by
  induction n generalizing f with
  | zero =>
    refine ⟨a, fun v x hx => ?_⟩
    rw [partD, tr f a x hx (dif op hf (inc hx)) (t x hx), zero_apply]
  | succ n ih =>
    refine ⟨a.1, fun v => ih (smooth_part op hf v) (a.2 v) ?_⟩
    have h := Van.sub op inc (smooth_part op (smooth_transport op hb hf) v)
      (smooth_transport op (smooth_part op hb v) hf) (t.2 v)
      (Van.moved op inc (smooth_part op hb v) hf a)
    exact h.congr op inc fun x hx =>
      commutator (dif op hb hx) (hf.contDiffAt (op.mem_nhds hx)) v

end

end QS.CoreZero
