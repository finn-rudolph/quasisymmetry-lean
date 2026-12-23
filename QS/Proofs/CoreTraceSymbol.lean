module

public import QS.Proofs.CoreTraceLimit
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Top-order calculus for the trace estimate. Applying a coordinate derivative
list, optionally after a Laplacian, fixes all smooth coefficients at the
base point of the normalization. A commutator loses one derivative. -/

public section
namespace QS.CoreTrace
open Filter Topology Set CoreVariation
open scoped ContDiff

variable {W : Set E3} {X Y : E3 → E3} {x : E3}
variable {f g : E3 → ℝ} {v z : ℝ} {n m : ℕ} {l : List (Fin 3)} {t : Bool}

theorem isLinOrder_pds (hW : IsOpen W) (hX : ContDiffOn ℝ ∞ X W)
    (hY : ContDiffOn ℝ ∞ Y W) (hf : IsLinOrder W n X Y f) :
    ∀ l : List (Fin 3), IsLinOrder W (n + l.length) X Y (pds l f)
  | [] => hf
  | i :: l => (isLinOrder_pds hW hX hY hf l).pd hW hX hY i

/-- The degree contributed by the optional trace. -/
@[expose] def extra (t : Bool) : ℕ := if t then 2 else 0

/-- Trace before taking derivatives. -/
@[expose] noncomputable def trOp (t : Bool) (f : E3 → ℝ) := if t then lap f else f

namespace Scale

variable (b : Scale W X Y x)
include b

theorem order_tr (t : Bool) (hf : IsLinOrder W n X Y f) :
    IsLinOrder W (n + extra t) X Y (trOp t f) := by
  cases t
  · exact hf
  · exact hf.laplace b.op b.sx b.sy

theorem order_test (t : Bool) (l : List (Fin 3)) (hf : IsLinOrder W n X Y f) :
    IsLinOrder W (n + extra t + l.length) X Y (pds l (trOp t f)) :=
  isLinOrder_pds b.op b.sx b.sy (b.order_tr t hf) l

/-- Commuting a smooth coefficient across derivatives leaves at most order
`n + extra t + l.length - 1`. The order-zero commutator vanishes identically. -/
theorem comm (t : Bool) (l : List (Fin 3)) (hf : IsLinOrder W n X Y f)
    (hg : ContDiffOn ℝ ∞ g W) :
    IsLinOrder W (n + extra t + l.length - 1) X Y
      (fun y => pds l (trOp t (fun a => g a * f a)) y - g y * pds l (trOp t f) y) := by
  induction l with
  | nil =>
    cases t
    · exact IsLinOrder.zero.congr fun _ _ => (sub_self _).symm
    · have h1 := (hf.mono (Nat.le_succ _)).mul_left (contDiffOn_lap b.op hg)
      have h2 := (IsLinOrder.sum Finset.univ
        (fun i y => pd i g y * pd i f y) fun i _ =>
          (hf.pd b.op b.sx b.sy i).mul_left (contDiffOn_pd b.op hg i)).const_mul 2
      refine (h1.add h2).congr fun y hy => ?_
      change _ = lap (fun a => g a * f a) y - g y * lap f y
      rw [lap_mul b.op hg (b.smooth hf) hy]
      ring
  | cons i l ih =>
    have h1 := (b.order_test t l hf).mul_left (contDiffOn_pd b.op hg i)
    have hf' := b.smooth (b.order_test t l hf)
    have hgf' := b.smooth (b.order_test t l (hf.mul_left hg))
    have hd : IsLinOrder W (n + extra t + l.length) X Y
        (pd i (fun y => pds l (trOp t (fun a => g a * f a)) y - g y * pds l (trOp t f) y)) := by
      by_cases h : n + extra t + l.length = 0
      · have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
        have ht : t = false := by cases t <;> simp [extra] at h ⊢
        subst l t
        exact IsLinOrder.zero.congr fun y hy => by
          simp only [pds_nil, trOp, Bool.false_eq_true, ↓reduceIte, sub_self, pd_const]
      · exact (ih.pd b.op b.sx b.sy i).mono (by omega)
    rw [List.length_cons, ← Nat.add_assoc, Nat.add_sub_cancel]
    refine (hd.add h1).congr fun y hy => ?_
    simp only [pds_cons]
    rw [pd_sub (differentiableAt_of_contDiffOn b.op hgf' hy)
          (differentiableAt_of_contDiffOn b.op (hg.mul hf') hy),
        pd_mul (differentiableAt_of_contDiffOn b.op hg hy)
          (differentiableAt_of_contDiffOn b.op hf' hy)]
    ring

theorem test_congr (t : Bool) (l : List (Fin 3)) (he : EqOn f g W) :
    EqOn (pds l (trOp t f)) (pds l (trOp t g)) W := by
  apply pds_congr b.op
  cases t
  · exact he
  · exact fun _ hy => lap_congr b.op he hy

theorem test_add (t : Bool) (l : List (Fin 3)) (hf : IsLinOrder W n X Y f)
    (hg : IsLinOrder W n X Y g) :
    EqOn (pds l (trOp t (fun y => f y + g y)))
      (fun y => pds l (trOp t f) y + pds l (trOp t g) y) W := by
  induction l with
  | nil =>
    cases t
    · exact fun _ _ => rfl
    · exact fun _ hy => lap_add b.op (b.smooth hf) (b.smooth hg) hy
  | cons i l ih =>
    intro y hy
    rw [pds_cons, pd_congr b.op ih i hy]
    exact pd_add (differentiableAt_of_contDiffOn b.op (b.smooth (b.order_test t l hf)) hy)
      (differentiableAt_of_contDiffOn b.op (b.smooth (b.order_test t l hg)) hy) i

theorem test_sum {ι : Type*} [Fintype ι] (t : Bool) (l : List (Fin 3))
    {F : ι → E3 → ℝ} (hF : ∀ i, IsLinOrder W n X Y (F i)) :
    EqOn (pds l (trOp t (fun y => ∑ i, F i y))) (fun y => ∑ i, pds l (trOp t (F i)) y) W := by
  induction l with
  | nil =>
    cases t
    · exact fun _ _ => rfl
    · exact fun _ hy => lap_sum b.op _ F (fun i _ => b.smooth (hF i)) hy
  | cons i l ih =>
    intro y hy
    rw [pds_cons, pd_congr b.op ih i hy]
    exact pd_sum _ (fun j => pds l (trOp t (F j))) (fun j _ =>
      differentiableAt_of_contDiffOn b.op (b.smooth (b.order_test t l (hF j))) hy) i

end Scale

/-- `Top b n t l f v` records the limit of the test applied to an expression
of order n. Total order never exceeds five. -/
structure Top (b : Scale W X Y x) (n : ℕ) (t : Bool) (l : List (Fin 3)) (f : E3 → ℝ)
    (v : ℝ) : Prop where
  order : IsLinOrder W n X Y f
  deg : n + extra t + l.length ≤ 5
  lim : b.Lim (pds l (trOp t f)) v

namespace Top

variable {b : Scale W X Y x}

theorem congr (hf : Top b n t l f v) (he : EqOn f g W) : Top b n t l g v :=
  ⟨hf.order.congr he, hf.deg, hf.lim.congr (b.test_congr t l he)⟩

theorem eq (hf : Top b n t l f v) (hg : Top b n t l g z) (he : EqOn f g W) : v = z :=
  (hf.congr he).lim.unique hg.lim

theorem zero (hf : Top b n t l f v) (hg : IsLinOrder W m X Y f)
    (hle : m + extra t + l.length ≤ 4) : v = 0 :=
  hf.lim.unique (b.low ((b.order_test t l hg).mono hle))

theorem add (hf : Top b n t l f v) (hg : Top b n t l g z) :
    Top b n t l (fun y => f y + g y) (v + z) :=
  ⟨hf.order.add hg.order, hf.deg,
    (hf.lim.add hg.lim).congr (b.test_add t l hf.order hg.order).symm⟩

theorem vanish (hf : Top b n t l f v) (he : ∀ y ∈ W, f y = 0) : v = 0 := by
  have h := hf.congr (g := fun _ => 0) (fun y hy => he y hy)
  have h1 := (h.add h).lim.unique ((h.congr fun y _ => (add_zero _).symm).lim)
  linarith


theorem mul (hf : Top b n t l f v) (hg : ContDiffOn ℝ ∞ g W) :
    Top b n t l (fun y => g y * f y) (g x * v) := by
  have h := b.low ((b.comm t l hf.order hg).mono (by have := hf.deg; omega))
  refine ⟨hf.order.mul_left hg, hf.deg, ?_⟩
  have h1 := h.add (hf.lim.mul hg)
  rw [zero_add] at h1
  exact h1.congr fun y _ => sub_add_cancel _ _

theorem scale (hf : Top b n t l f v) (r : ℝ) :
    Top b n t l (fun y => r * f y) (r * v) := hf.mul contDiffOn_const

theorem sub (hf : Top b n t l f v) (hg : Top b n t l g z) :
    Top b n t l (fun y => f y - g y) (v - z) := by
  simpa only [neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem sum {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → E3 → ℝ} {V : ι → ℝ}
    (hF : ∀ i, Top b n t l (F i) (V i)) :
    Top b n t l (fun y => ∑ i, F i y) (∑ i, V i) :=
  ⟨IsLinOrder.sum _ _ fun i _ => (hF i).order, (hF (Classical.arbitrary ι)).deg,
    (Scale.Lim.sum (fun i => (hF i).lim)).congr (b.test_sum t l fun i => (hF i).order).symm⟩

/-- Move the innermost derivative onto the argument of the test, including
the case where it has to commute through the trace. -/
theorem takePD (l : List (Fin 3)) (i : Fin 3) (hf : Top b n t (l ++ [i]) f v) :
    Top b (n + 1) t l (pd i f) v := by
  refine ⟨hf.order.pd b.op b.sx b.sy i, ?_, hf.lim.congr ?_⟩
  · have hd := hf.deg
    simp only [List.length_append, List.length_cons, List.length_nil] at hd
    omega
  · have hp : ∀ r, pds (r ++ [i]) (trOp t f) = pds r (pd i (trOp t f)) := by
      intro r
      induction r with
      | nil => rfl
      | cons k r ih => rw [List.cons_append, pds_cons, ih, pds_cons]
    rw [hp]
    apply pds_congr b.op
    cases t
    · exact fun _ _ => rfl
    · exact fun _ hy => (lap_pd b.op (b.smooth hf.order) i hy).symm

theorem takeLap (hf : Top b n true l f v) : Top b (n + 2) false l (lap f) v :=
  ⟨hf.order.laplace b.op b.sx b.sy, hf.deg, hf.lim⟩

end Top
end QS.CoreTrace
