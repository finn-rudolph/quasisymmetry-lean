module

public import QS.Proofs.AlgFastRowsFlat
import QS.Lib.CertSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Evaluate supported rows on the Taylor germs. We need the
fourth and fifth derivatives as well as the original state slots. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}


open Pressure TaylorField Filter Topology
open scoped ContDiff

def Matches (f : ℝ → ℝ) (x : state d s) : Prop :=
  ContDiffAt ℝ ∞ f s ∧ taylorAt f s = x.val

namespace Matches

variable {x y : state d s} {f g : ℝ → ℝ}

theorem int (n : ℤ) : Matches (fun _ => (n:ℝ)) (n : state d s) := by
  refine ⟨contDiffAt_const,?_⟩
  rw [taylor_const,Complex.ofReal_intCast,map_intCast]
  rfl

theorem one : Matches (fun _ => (1:ℝ)) (1 : state d s) := by simpa using int (d := d) (s := s) 1

theorem add (h : Matches f x) (k : Matches g y) : Matches (fun t => f t + g t) (x+y) :=
  ⟨h.1.add k.1,by rw [taylor_add h.1 k.1,h.2,k.2]; rfl⟩

theorem sub (h : Matches f x) (k : Matches g y) : Matches (fun t => f t - g t) (x-y) :=
  ⟨h.1.sub k.1,by rw [taylor_sub h.1 k.1,h.2,k.2]; rfl⟩

theorem mul (h : Matches f x) (k : Matches g y) : Matches (fun t => f t * g t) (x*y) :=
  ⟨h.1.mul k.1,by rw [taylor_mul h.1 k.1,h.2,k.2]; rfl⟩

theorem pow (h : Matches f x) (n : ℕ) : Matches (fun t => f t ^ n) (x^n) :=
  ⟨h.1.pow _,by rw [taylor_pow h.1,h.2]; exact (map_pow (state d s).val x n).symm⟩

theorem row {a : ℕ → ℝ → ℝ} {e : ℕ → state d s} {ks : List ℕ} {n : ℕ} {p : CPoly}
    (hs : suppOk ks n (orAll p) = true) (h : ∀ i ∈ ks, Matches (a i) (e i)) :
    Matches (fun t => eval (fun i => a i t) p) (eval e p) := by
  have hm (r : ℤ × ℕ) (hr : r ∈ p) :
      Matches (fun t => mono (fun i => a i t) r.2) (mono e r.2) := by
    suffices ∀ b : ℕ, Matches (fun t => ∏ i ∈ Finset.range b, a i t ^ digit r.2 i)
        (∏ i ∈ Finset.range b, e i ^ digit r.2 i) from this _
    intro b
    induction b with
    | zero => simp only [Finset.range_zero,Finset.prod_empty]; exact one
    | succ b ih =>
      simp only [Finset.prod_range_succ]
      by_cases he : digit r.2 b = 0
      · simp only [he,pow_zero,mul_one]; exact ih
      have hb := suppOk_spec hs b (ne_of_gt ((Nat.pos_of_ne_zero he).trans_le
        (digit_le_orAll hr b)))
      exact ih.mul ((h b hb).pow _)
  clear h hs
  induction p with
  | nil => simp only [eval_nil]; simpa using int (d := d) (s := s) 0
  | cons r p ih =>
    simp only [eval_cons]
    exact ((int r.1).mul (hm _ List.mem_cons_self)).add
      (ih fun t ht => hm t (List.mem_cons_of_mem _ ht))

end Matches

def raw (d : PressureData) (i : ℕ) := vars (ParticularAlg.Rows.auxData (d.without 3)) i

theorem raw_input (h : Chart d J s) (i : ℕ) (hi : i ∈ supportedSlots) :
    Matches (raw d i) (inputs d s i) := by
  have hu : i ∈ Symbols.slots ∨ i ∈ [9,10,16,17,23,24] := by
    have hh : ∀ j ∈ supportedSlots, j ∈ Symbols.slots ∨ j ∈ [9,10,16,17,23,24] := by decide
    exact hh i hi
  rcases hu with hi|hi
  · have he : raw d i = vars (ParticularAlg.Rows.auxData d) i := by
      simp only [Symbols.slots,List.mem_cons,List.mem_nil_iff,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
        rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals rfl
    rw [he]
    exact ⟨(contDiffOn_vars (ParticularAlg.Rows.auxRegular h.regular) i).contDiffAt
      (h.regular.isOpen.mem_nhds h.center),
      ((input_value i hi).trans (lift_spec h.regular h.center h.particular i hi)).symm⟩
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hi
    have hz : Matches (fun _ => (0:ℝ)) (0:state d s) := by simpa using Matches.int (d := d) (s := s) 0
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨(contDiffOn_vars (ParticularAlg.Rows.auxRegular h.regular) 9).contDiffAt
        (h.regular.isOpen.mem_nhds h.center),?_⟩
      change taylorAt (deriv^[4] d.pD) s = _
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,taylor_deriv]
      rfl
    · refine ⟨(contDiffOn_vars (ParticularAlg.Rows.auxRegular h.regular) 10).contDiffAt
        (h.regular.isOpen.mem_nhds h.center),?_⟩
      change taylorAt (deriv^[5] d.pD) s = _
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,taylor_deriv]
      rfl
    · refine ⟨(contDiffOn_vars (ParticularAlg.Rows.auxRegular h.regular) 16).contDiffAt
        (h.regular.isOpen.mem_nhds h.center),?_⟩
      change taylorAt (deriv^[4] d.Yc) s = _
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,taylor_deriv]
      rfl
    · refine ⟨(contDiffOn_vars (ParticularAlg.Rows.auxRegular h.regular) 17).contDiffAt
        (h.regular.isOpen.mem_nhds h.center),?_⟩
      change taylorAt (deriv^[5] d.Yc) s = _
      simp only [Function.iterate_succ_apply',Function.iterate_zero_apply,taylor_deriv]
      rfl
    · exact hz
    · exact hz

end

end QS.ParticularAlg.Fast.Rows.Bridge
