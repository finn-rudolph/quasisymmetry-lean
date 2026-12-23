module

public import QS.Lib.ParticularAlgTilt
public import QS.Proofs.ParticularAlgState
import QS.Lib.CertSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Evaluate a pressure row on ordinary smooth Taylor series. This uses
no identity theorem and works for arbitrary real profile values. In the
particular regime the four early oscillators give constant slots. -/

@[expose] public section

namespace QS.ParticularAlg

open Cert RowLift Symbols Pressure PressureRowModel TaylorField LaurentSeries Filter Topology
open scoped ContDiff

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem taylor_mono {x : ℕ → ℝ → ℝ} (h : ∀ i, ContDiffAt ℝ ∞ (x i) s) (m : ℕ) :
    ContDiffAt ℝ ∞ (fun t => mono (fun i => x i t) m) s ∧
    taylorAt (fun t => mono (fun i => x i t) m) s = mono (fun i => taylorAt (x i) s) m := by
  suffices ∀ j, ContDiffAt ℝ ∞ (fun t => ∏ i ∈ Finset.range j, x i t ^ digit m i) s ∧
      taylorAt (fun t => ∏ i ∈ Finset.range j, x i t ^ digit m i) s =
        ∏ i ∈ Finset.range j, taylorAt (x i) s ^ digit m i from this m
  intro j
  induction j with
  | zero => simp [taylor_const, contDiffAt_const]
  | succ j ih =>
    simp only [Finset.prod_range_succ]
    exact ⟨ih.1.mul ((h j).pow _), by rw [taylor_mul ih.1 ((h j).pow _), ih.2, taylor_pow (h j)]⟩

theorem taylor_input (hr : d.RegularOn J) (hs : s ∈ J) (p : CPoly) :
    taylorAt (inputValue d p) s = eval (fun i => taylorAt (vars d i) s) p := by
  have h := fun i => (contDiffOn_vars hr i).contDiffAt (hr.isOpen.mem_nhds hs)
  induction p with
  | nil =>
    rw [show inputValue d [] = fun _ => (0 : ℝ) from funext fun _ => eval_nil _]
    simp [taylor_const]
  | cons a p ih =>
    have hm := taylor_mono h a.2
    have he : inputValue d (a :: p) = fun t => (a.1 : ℝ) * mono (fun i => vars d i t) a.2 +
        inputValue d p t := funext fun _ => eval_cons _ _ _
    rw [he, taylor_add (contDiffAt_const.mul hm.1)
      ((contDiffOn_inputValue hr p).contDiffAt (hr.isOpen.mem_nhds hs)),
      taylor_mul contDiffAt_const hm.1, hm.2, taylor_const, ih, eval_cons]
    push_cast
    rw [map_intCast]

private theorem eval_depends {p : CPoly} {x y : ℕ → Germ}
    (h : ∀ t ∈ p, ∀ i, digit t.2 i ≠ 0 → x i = y i) : eval x p = eval y p := by
  induction p with
  | nil => simp
  | cons a p ih =>
    rw [eval_cons, eval_cons, ih (fun _ hu => h _ (List.mem_cons_of_mem _ hu))]
    have hm : mono x a.2 = mono y a.2 := by
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hd : digit a.2 i = 0
      · simp [hd]
      rw [h a List.mem_cons_self i hd]
    rw [hm]

theorem taylor_of_input_zero {p : CPoly} {x : ℕ → Germ} {l : List ℕ}
    (hr : d.RegularOn J) (hs : s ∈ J) (hl : suppOk l 39 (orAll p) = true)
    (hx : ∀ i ∈ l, x i = taylorAt (vars d i) s)
    (hz : ∀ u ∈ J, inputValue d p u = 0) : eval x p = 0 := by
  have he : inputValue d p =ᶠ[𝓝 s] fun _ => 0 :=
    eventuallyEq_of_mem (hr.isOpen.mem_nhds hs) hz
  have h := eval_depends (p := p) (x := x) (y := fun i => taylorAt (vars d i) s)
    fun _ ht i hi => hx i
      (suppOk_spec hl i (ne_of_gt ((Nat.pos_of_ne_zero hi).trans_le (digit_le_orAll ht i))))
  rw [h, ← taylor_input hr hs, taylor_congr he, taylor_const]
  simp

theorem taylor_real (f : ℝ → ℝ) (s : ℝ) : laurentConj (taylorAt f s) = taylorAt f s := by
  rw [taylor_eq, laurentConj_realToLaurent]

def frequency (d : PressureData) := algebraMap ℂ Germ (d.profiles.n : ℂ)

def constants (d : PressureData) (s : ℝ) (i : ℕ) : ℂ := vars (Rows.auxData d) i s

def lift (d : PressureData) (s : ℝ) :=
  Tilt.initial (constants d s) (taylorAt d.k s) (frequency d) (taylorAt d.x s)
    (taylorAt d.pD s) (taylorAt d.Yc s)

private theorem mode_const {f : ℝ → ℝ} (ho : IsOpen J) (hs : s ∈ J)
    (h : ∀ l ∈ J, f l = 0) : algebraMap ℂ Germ (f s : ℂ) = taylorAt f s := by
  have he : f =ᶠ[𝓝 s] fun _ => f s :=
    eventuallyEq_of_mem (ho.mem_nhds hs) fun t ht => (h t ht).trans (h s hs).symm
  rw [taylor_congr he, taylor_const]

theorem lift_spec (hr : d.RegularOn J) (hs : s ∈ J) (hp : d.ParticularThrough J 2) :
    ∀ i ∈ slots, lift d s i = taylorAt (vars (Rows.auxData d) i) s := by
  have hm := hp 1 1 (by decide) (by exact ⟨by decide, by decide, rfl⟩)
  have hn := hp 2 2 (by decide) (by exact ⟨by decide, by decide, rfl⟩)
  intro i hi
  simp only [slots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · exact (taylor_inv (hr.curvature.contDiffAt (hr.isOpen.mem_nhds hs)) (k_ne hr hs)).symm
  · exact (taylor_const d.profiles.n s).symm
  · exact (taylor_const d.profiles.n⁻¹ s).symm
  · rfl
  · rfl
  · exact (taylor_deriv d.pD s).symm
  · change _ = taylorAt (deriv (deriv d.pD)) s
    rw [taylor_deriv, taylor_deriv]; rfl
  · change _ = taylorAt (deriv (deriv (deriv d.pD))) s
    rw [taylor_deriv, taylor_deriv, taylor_deriv]; rfl
  · rfl
  · exact (taylor_deriv d.Yc s).symm
  · change _ = taylorAt (deriv (deriv d.Yc)) s
    rw [taylor_deriv, taylor_deriv]; rfl
  · change _ = taylorAt (deriv (deriv (deriv d.Yc))) s
    rw [taylor_deriv, taylor_deriv, taylor_deriv]; rfl
  · exact mode_const (f := d.modes.a 1 1) hr.isOpen hs fun l hl => (hm l hl).1
  · exact mode_const (f := d.modes.b 1 1) hr.isOpen hs fun l hl => (hm l hl).2
  · exact mode_const (f := d.modes.a 2 2) hr.isOpen hs fun l hl => (hn l hl).1
  · exact mode_const (f := d.modes.b 2 2) hr.isOpen hs fun l hl => (hn l hl).2
  all_goals simp only [lift, Tilt.initial, Tilt.input, vars, constants, taylor_const]

theorem lift_rows (hr : d.RegularOn J) (hs : s ∈ J) (hp : d.ParticularThrough J 2)
    (h4 : P4 d J) :
    eval (lift d s) jet_Q2_0 = 0 ∧ eval (lift d s) angularRow = 0 := by
  have h := lift_spec hr hs hp
  constructor
  · apply taylor_of_input_zero (Rows.auxRegular hr) hs radial_slots h
    intro l hl
    rw [Rows.q_identity hr (ratesOn_of_riccatiOn hr h4.1) hl, (h4.2 l hl).1, mul_zero]
  · apply taylor_of_input_zero (Rows.auxRegular hr) hs angular_slots h
    intro l hl
    unfold inputValue angularRow
    rw [eval_addP]
    exact (Rows.reduced hr h4 hl).2

theorem taylor_x_rate (hr : d.RegularOn J) (hR : d.RatesOn J) (hs : s ∈ J) :
    derivative ℂ (taylorAt d.x s) = taylorAt d.x s ^ 2 +
      Tilt.W (taylorAt d.k s) (frequency d) (taylorAt d.Yc s) := by
  let n := d.profiles.n
  let i := fun t => (d.k t)⁻¹
  have hJ := hr.isOpen.mem_nhds hs
  have hk := hr.curvature.contDiffAt hJ
  have hi : ContDiffAt ℝ ∞ i s := hk.inv (k_ne hr hs)
  have hn : ContDiffAt ℝ ∞ (fun _ => n) s := contDiffAt_const
  have h₂ : ContDiffAt ℝ ∞ (fun _ => (2 : ℝ)) s := contDiffAt_const
  have hx := (contDiffOn_x hr).contDiffAt hJ
  have hT := (contDiffOn_Yc hr).contDiffAt hJ
  have h : deriv d.x =ᶠ[𝓝 s] fun t =>
      (2 * i t ^ 2 * n * d.Yc t + n ^ 2 - i t ^ 4 * n ^ 2) + d.x t ^ 2 := by
    filter_upwards [hJ] with l hl
    change deriv (vars d 4) l = _
    rw [deriv_vars_x hr hR hl]
    simp only [vars, n, i]
    ring
  have h₁ := ((h₂.mul (hi.pow 2)).mul hn).mul hT
  have h₄ := (hi.pow 4).mul (hn.pow 2)
  rw [← taylor_deriv, taylor_congr h, taylor_add ((h₁.add (hn.pow 2)).sub h₄) (hx.pow 2),
    taylor_sub (h₁.add (hn.pow 2)) h₄, taylor_add h₁ (hn.pow 2),
    taylor_mul ((h₂.mul (hi.pow 2)).mul hn) hT, taylor_mul (h₂.mul (hi.pow 2)) hn,
    taylor_mul h₂ (hi.pow 2), taylor_mul (hi.pow 4) (hn.pow 2), taylor_pow hx, taylor_pow hn,
    taylor_pow hi, taylor_pow hi, taylor_const, taylor_const]
  unfold i
  rw [taylor_inv hk (k_ne hr hs)]
  unfold Tilt.W frequency n
  push_cast
  rw [map_ofNat]
  ring

theorem moves_of_rate (hr : d.RegularOn J) (hs : s ∈ J)
    (hk : deriv d.k s ≠ 0) : d.MovesOn J := by
  by_contra h
  unfold PressureData.MovesOn at h
  push Not at h
  have he : d.k =ᶠ[𝓝 s] fun _ => d.k s :=
    eventuallyEq_of_mem (hr.isOpen.mem_nhds hs) fun _ ht => h _ ht s hs
  exact hk (he.deriv_eq.trans (deriv_const _ _))

end

end QS.ParticularAlg
