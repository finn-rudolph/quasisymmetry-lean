module

public import QS.Proofs.QuarticRigidityTransport
public import Mathlib.Algebra.Polynomial.Eval.Defs
import QS.Lib.PressureRowModelVars
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Separation.Connected
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Reduction of the constant-curvature case to arcs with moving x.
Work on a smaller open ball with moving x and T = Yc either identically
zero or nowhere zero. This needs no hypothesis of analyticity. -/

public section

namespace QS.Quartic

open PressureRowModel

variable {d : PressureData} {J : Set ℝ} {k : ℝ}

structure FixedK (d : PressureData) (J : Set ℝ) (k : ℝ) : Prop where
  regular : d.RegularOn J
  particular : d.ParticularThrough J 4
  rows : Pressure.P5 d J
  connected : IsPreconnected J
  nonempty : J.Nonempty
  const : ∀ l ∈ J, d.k l = k

namespace FixedK

theorem restrict (h : FixedK d J k) {U : Set ℝ} (ho : IsOpen U) (hu : U ⊆ J)
    (hj : IsPreconnected U) (hn : U.Nonempty) : FixedK d U k := by
  let r := h.regular
  refine ⟨⟨ho, r.transverse, fun l hl => r.positive l (hu hl), r.curvature.mono hu,
    r.torsion.mono hu, r.tilt.mono hu, ?_⟩,
    fun j m hjm hs l hl => h.particular j m hjm hs l (hu hl),
    ⟨⟨fun l hl => h.rows.1.1 l (hu hl), fun l hl => h.rows.1.2 l (hu hl)⟩,
      fun l hl => h.rows.2 l (hu hl)⟩, hj, hn, fun l hl => h.const l (hu hl)⟩
  intro j m hjm hs
  obtain ⟨ha, hb, he⟩ := r.modes j m hjm hs
  exact ⟨ha.mono hu, hb.mono hu, fun l hl => he l (hu hl)⟩

theorem pos (h : FixedK d J k) : 0 < k := by
  obtain ⟨l, hl⟩ := h.nonempty
  exact (h.const l hl) ▸ h.regular.positive l hl

theorem of_zero_dx (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l = 0) : d.ConstantOn J := by
  obtain ⟨t, ht⟩ := h.nonempty
  have hr := h.regular
  have hc : ∀ l ∈ J, d.σ l = d.σ t := by
    intro l hl
    apply mul_left_cancel₀ (neg_ne_zero.mpr hr.transverse)
    exact hr.isOpen.is_const_of_deriv_eq_zero h.connected
      ((contDiffOn_x hr).differentiableOn (by simp)) hx hl ht
  refine ⟨k, d.τ t, d.σ t, ?_⟩
  intro l hl
  refine ⟨h.const l hl, ?_, hc l hl⟩
  have he (s : ℝ) (hs : s ∈ J) := h.rows.1.1 s hs
  have e := he l hl
  have f := he t ht
  rw [deriv_of_eqOn hr.isOpen hc hl, PressureData.kSq, h.const l hl, hc l hl] at e
  rw [deriv_of_eqOn hr.isOpen hc ht, PressureData.kSq, h.const t ht] at f
  linarith only [e, f]

theorem ball (h : FixedK d J k) {t : ℝ} (ht : t ∈ J) {f : ℝ → ℝ}
    (hd : ContinuousOn f J) (hn : f t ≠ 0) :
    ∃ U, U ⊆ J ∧ FixedK d U k ∧ ∀ l ∈ U, f l ≠ 0 := by
  have he := (hd.continuousAt (h.regular.isOpen.mem_nhds ht)).eventually_ne hn
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.mp ((h.regular.isOpen.eventually_mem ht).and he)
  have hu : Metric.ball t r ⊆ J := fun x hx => (hb hx).1
  exact ⟨_, hu, h.restrict Metric.isOpen_ball hu (convex_ball t r).isPreconnected
    ⟨t, Metric.mem_ball_self hr⟩, fun x hx => (hb hx).2⟩

theorem subarc (h : FixedK d J k) (hm : ¬d.ConstantOn J) :
    ∃ U, FixedK d U k ∧ (∀ l ∈ U, deriv d.x l ≠ 0) ∧
      ((∀ l ∈ U, d.Yc l = 0) ∨ (∀ l ∈ U, d.Yc l ≠ 0)) := by
  obtain ⟨l, hl, hd⟩ : ∃ l ∈ J, deriv d.x l ≠ 0 := by
    by_contra! hz
    exact hm (h.of_zero_dx hz)
  have hr := h.regular
  obtain ⟨V, _, hv, hdx⟩ := h.ball hl
    (contDiffOn_iterate_deriv hr.isOpen (contDiffOn_x hr) 1).continuousOn hd
  by_cases h0 : ∀ l ∈ V, d.Yc l = 0
  · exact ⟨V, hv, hdx, Or.inl h0⟩
  push Not at h0
  obtain ⟨t, ht, hn⟩ := h0
  obtain ⟨U, hu, hc, hT⟩ := hv.ball ht (contDiffOn_Yc hv.regular).continuousOn hn
  exact ⟨U, hc, fun x hx => hdx x (hu hx), Or.inr hT⟩

theorem infinite_x (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0) :
    (d.x '' J).Infinite := by
  apply (h.connected.image _ (contDiffOn_x h.regular).continuousOn).infinite_of_nontrivial
  by_contra hn
  obtain ⟨l, hl⟩ := h.nonempty
  have hs := Set.not_nontrivial_iff.mp hn
  exact hx l hl (deriv_of_eqOn (c := d.x l) h.regular.isOpen
    (fun y hy => hs (Set.mem_image_of_mem d.x hy) (Set.mem_image_of_mem d.x hl)) hl)

open Polynomial

theorem infinite_T (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0) {H : ℝ}
    (he : ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H) : (d.Yc '' J).Infinite := by
  apply (h.connected.image _ (contDiffOn_Yc h.regular).continuousOn).infinite_of_nontrivial
  by_contra hn
  obtain ⟨t, ht⟩ := h.nonempty
  have hs := Set.not_nontrivial_iff.mp hn
  have hf : (X : ℝ[X]) ^ 2 = C (H - d.Yc t ^ 2) := by
    apply eq_of_infinite_eval_eq
    apply (h.infinite_x hx).mono
    rintro _ ⟨l, hl, rfl⟩
    change eval _ _ = eval _ _
    have hy : d.Yc l = d.Yc t :=
      hs (Set.mem_image_of_mem d.Yc hl) (Set.mem_image_of_mem d.Yc ht)
    rw [eval_pow, eval_X, eval_C, ← hy]
    linarith only [he l hl]
  have h0 := congrArg (eval 0) hf
  have h1 := congrArg (eval 1) hf
  simp only [eval_pow, eval_X, eval_C, zero_pow (by decide : 2 ≠ 0), one_pow] at h0 h1
  exact zero_ne_one (h0.trans h1.symm)

/-- The even part in x of any identity reduced by x² = H − T² vanishes.
Use large real T on the polynomial identity after squaring. -/
theorem even_zero (h : FixedK d J k) (hx : ∀ l ∈ J, deriv d.x l ≠ 0) {H : ℝ}
    (he : ∀ l ∈ J, d.x l ^ 2 + d.Yc l ^ 2 = H) {p q : ℝ[X]}
    (hz : ∀ l ∈ J, p.eval (d.Yc l) + d.x l * q.eval (d.Yc l) = 0) : p = 0 := by
  have hf : p ^ 2 = (C H - X ^ 2) * q ^ 2 := by
    apply eq_of_infinite_eval_eq
    apply (h.infinite_T hx he).mono
    rintro _ ⟨l, hl, rfl⟩
    change eval _ _ = eval _ _
    rw [eval_pow, eval_mul, eval_sub, eval_C, eval_pow, eval_X, eval_pow,
      eq_neg_of_add_eq_zero_left (hz l hl), neg_sq, mul_pow,
      show H - d.Yc l ^ 2 = d.x l ^ 2 by linarith only [he l hl]]
  apply eq_of_infinite_eval_eq
  apply (Set.Ioi_infinite (H + 1)).mono
  intro y hy
  change H + 1 < y at hy
  change p.eval y = eval y 0
  have hfy := congrArg (eval y) hf
  simp only [eval_pow, eval_mul, eval_sub, eval_C, eval_X] at hfy
  rw [eval_zero]
  apply sq_eq_zero_iff.mp
  exact le_antisymm (hfy.trans_le (mul_nonpos_of_nonpos_of_nonneg
    (by nlinarith [sq_nonneg (y - 1)]) (sq_nonneg _))) (sq_nonneg _)

end FixedK

end QS.Quartic
