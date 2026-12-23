module

public import QS.Proofs.FlatFrontierFixedLocal
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring

/-! Uniform orders in the slope norm. Only polynomials of degree at most two occur. Both chart
derivatives keep the degree, because the slope is fixed throughout an open component. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FlatCollar FrontierStrip

abbrev Family := ℝ → Field

structure Degree (ε L : ℝ) (i : ℕ) (f : Family) : Prop where
  reg : ∀ r, SmoothPeriod ε L (f r)
  jet_bound : ∀ w, ∃ C : ℝ, 0 < C ∧ ∀ r, ∀ y : Plane, y.1 ∈ Ioo 0 ε →
    ‖jet w (f r) y‖ ≤ C * slopeNorm r ^ i

namespace Degree

variable {ε L : ℝ} {a : Field} {f g : Family} {i j : ℕ}

theorem bound (hf : Degree ε L i f) :
    ∃ C : ℝ, 0 < C ∧ ∀ r, ∀ y : Plane, y.1 ∈ Ioo 0 ε → ‖f r y‖ ≤ C * slopeNorm r ^ i :=
  hf.jet_bound []

theorem increase (hf : Degree ε L i f) (h : i ≤ j) : Degree ε L j f := by
  refine ⟨hf.reg,fun w => ?_⟩
  obtain ⟨C,hC,H⟩ := hf.jet_bound w
  exact ⟨C,hC,fun r y hy => (H r y hy).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (slopeNorm_one_le r) h) hC.le)⟩

theorem smooth (hε : 0 < ε) (hL : 0 < L) (ha : SmoothPeriod ε L a) :
    Degree ε L 0 (fun _ => a) := by
  refine ⟨fun _ => ha,fun w => ?_⟩
  obtain ⟨C,hC,H⟩ := (jet_smooth hε ha w).bound hL
  refine ⟨C,hC,fun _ y hy => ?_⟩
  rw [pow_zero,mul_one]
  exact H y.1 (Ioo_subset_Icc_self hy) y.2

private theorem jet_const (w : List Bool) (a : ℂ) (y : Plane) :
    ‖jet w (fun _ => a) y‖ ≤ ‖a‖ := by
  induction w generalizing a with
  | nil => exact le_rfl
  | cons b w ih =>
    cases b
    · have h : chartX (fun _ => a) = (fun _ => 0) := by funext z; exact deriv_const _ _
      rw [jet,h]
      exact (ih 0).trans (by simp)
    · have h : dm (fun _ => a) = (fun _ => 0) := by funext z; exact deriv_const _ _
      rw [jet,h]
      exact (ih 0).trans (by simp)

theorem slope (ε L : ℝ) : Degree ε L 1 (fun r _ => r) := by
  refine ⟨fun r => SmoothPeriod.const r,fun w => ⟨1,one_pos,fun r y _ => ?_⟩⟩
  refine (jet_const w r y).trans ?_
  rw [one_mul,pow_one,Complex.norm_real,Real.norm_eq_abs,slopeNorm,
    Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  linarith

theorem M (hf : Degree ε L i f) (hε : 0 < ε) : Degree ε L i (fun r => dm (f r)) :=
  ⟨fun r => md.regular hε (hf.reg r),fun w => hf.jet_bound (true :: w)⟩

theorem X (hf : Degree ε L i f) (hε : 0 < ε) : Degree ε L i (fun r => chartX (f r)) :=
  ⟨fun r => xd.regular hε (hf.reg r),fun w => hf.jet_bound (false :: w)⟩

theorem add (hf : Degree ε L i f) (hg : Degree ε L i g) :
    Degree ε L i (fun r => f r + g r) := by
  refine ⟨fun r => (hf.reg r).add (hg.reg r),fun w => ?_⟩
  obtain ⟨C,hC,F⟩ := hf.jet_bound w
  obtain ⟨B,hB,G⟩ := hg.jet_bound w
  refine ⟨C+B,add_pos hC hB,fun r y hy => ?_⟩
  rw [(jet_add_local (hf.reg r) (hg.reg r) hy w).self_of_nhds,Pi.add_apply,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (F r y hy) (G r y hy))

theorem mul (hf : Degree ε L i f) (hg : Degree ε L j g) (hε : 0 < ε) :
    Degree ε L (i+j) (fun r => f r * g r) := by
  refine ⟨fun r => (hf.reg r).mul (hg.reg r),fun w => ?_⟩
  induction w generalizing f g with
  | nil =>
    obtain ⟨C,hC,F⟩ := hf.bound
    obtain ⟨B,hB,G⟩ := hg.bound
    refine ⟨C*B,mul_pos hC hB,fun r y hy => ?_⟩
    rw [jet,Pi.mul_apply,norm_mul,pow_add,mul_mul_mul_comm C B]
    exact mul_le_mul (F r y hy) (G r y hy) (norm_nonneg _) ((norm_nonneg _).trans (F r y hy))
  | cons b w ih =>
    have step {D : Field → Field} {v : Plane} (hd : Direction D v)
        (df : Degree ε L i (fun r => D (f r))) (dg : Degree ε L j (fun r => D (g r))) :
        ∃ C : ℝ, 0 < C ∧ ∀ r, ∀ y : Plane, y.1 ∈ Ioo 0 ε →
          ‖jet w (D (f r * g r)) y‖ ≤ C * slopeNorm r ^ (i+j) := by
      obtain ⟨C,hC,F⟩ := ih hf dg
      obtain ⟨B,hB,G⟩ := ih df hg
      refine ⟨C+B,add_pos hC hB,fun r y hy => ?_⟩
      have he := (jet_local w (hd.mul_local (hf.reg r) (hg.reg r) hy)).trans
        (jet_add_local ((hf.reg r).mul (dg.reg r)) ((df.reg r).mul (hg.reg r)) hy w)
      rw [he.self_of_nhds,Pi.add_apply,add_mul]
      exact (norm_add_le _ _).trans (add_le_add (F r y hy) (G r y hy))
    cases b
    · exact step xd (hf.X hε) (hg.X hε)
    · exact step md (hf.M hε) (hg.M hε)

end Degree
end QS.FlatFixed
