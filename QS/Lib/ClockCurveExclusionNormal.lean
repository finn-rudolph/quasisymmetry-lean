module

public import QS.Lib.ClockCurveExclusionZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! A pair of Frenet components is regular in the frame
U=(N−jL)/k, V=kL when kN and (L+jN)/k are regular. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock TaylorField LaurentSeries
open scoped ContDiff

noncomputable section

structure Normal {u : Curve} (w : EndPlace u) (j : ℂ) (f g : ℝ → ℝ) : Prop where
  nf : ContDiffAt ℝ ∞ f u.s
  lf : ContDiffAt ℝ ∞ g u.s
  U : u.k * taylorAt f u.s ∈ w.ring
  V : (taylorAt g u.s + c j * taylorAt f u.s) / u.k ∈ w.ring

namespace Normal

variable {u : Curve} {w : EndPlace u} {j : ℂ} {f g p q b : ℝ → ℝ}

theorem zero : Normal w j 0 0 := by
  refine ⟨contDiffAt_const, contDiffAt_const, ?_, ?_⟩ <;>
    simp only [Pi.zero_def, taylor_const, Complex.ofReal_zero, map_zero, mul_zero, add_zero,
      zero_div, zero_mem]

theorem add (h : Normal w j f g) (h' : Normal w j p q) : Normal w j (f+p) (g+q) := by
  refine ⟨h.nf.add h'.nf, h.lf.add h'.lf, ?_, ?_⟩
  · rw [Pi.add_def, taylor_add h.nf h'.nf, mul_add]
    exact add_mem h.U h'.U
  · rw [Pi.add_def, Pi.add_def, taylor_add h.nf h'.nf, taylor_add h.lf h'.lf]
    convert add_mem h.V h'.V using 1
    ring

theorem sub (h : Normal w j f g) (h' : Normal w j p q) : Normal w j (f-p) (g-q) := by
  refine ⟨h.nf.sub h'.nf, h.lf.sub h'.lf, ?_, ?_⟩
  · rw [Pi.sub_def, taylor_sub h.nf h'.nf, mul_sub]
    exact sub_mem h.U h'.U
  · rw [Pi.sub_def, Pi.sub_def, taylor_sub h.nf h'.nf, taylor_sub h.lf h'.lf]
    convert sub_mem h.V h'.V using 1
    ring

theorem scale (h : Normal w j f g) (hb : b ∈ germs w.ring u.s) :
    Normal w j (b*f) (b*g) := by
  refine ⟨hb.1.mul h.nf, hb.1.mul h.lf, ?_, ?_⟩
  · rw [Pi.mul_def, taylor_mul hb.1 h.nf, mul_left_comm]
    exact mul_mem hb.2 h.U
  · rw [Pi.mul_def, Pi.mul_def, taylor_mul hb.1 h.nf, taylor_mul hb.1 h.lf]
    convert mul_mem hb.2 h.V using 1
    ring

theorem scale' (h : Normal w j f g) (hb : b ∈ germs w.ring u.s) :
    Normal w j (f*b) (g*b) := by
  rw [mul_comm f, mul_comm g]
  exact h.scale hb

theorem sum {ι : Type*} {s : Finset ι} {F G : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Normal w j (F i) (G i)) : Normal w j (∑ i ∈ s, F i) (∑ i ∈ s, G i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using (zero (w := w) (j := j))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun a ha => h a (Finset.mem_insert_of_mem ha)))

theorem wedge (h : Normal w j f g) (h' : Normal w j p q) : f*q-g*p ∈ germs w.ring u.s := by
  refine ⟨(h.nf.mul h'.lf).sub (h.lf.mul h'.nf), ?_⟩
  rw [Pi.sub_def, Pi.mul_def, Pi.mul_def, taylor_sub (h.nf.mul h'.lf) (h.lf.mul h'.nf),
    taylor_mul h.nf h'.lf, taylor_mul h.lf h'.nf]
  convert sub_mem (mul_mem h.U h'.V) (mul_mem h.V h'.U) using 1
  have hk := u.nk
  field_simp
  ring

theorem inner (a : ZeroFrame w j) (h : Normal w j f g) (h' : Normal w j p q) :
    f*p+g*q ∈ germs w.ring u.s := by
  refine ⟨(h.nf.mul h'.nf).add (h.lf.mul h'.lf), ?_⟩
  rw [Pi.add_def, Pi.mul_def, Pi.mul_def, taylor_add (h.nf.mul h'.nf) (h.lf.mul h'.lf),
    taylor_mul h.nf h'.nf, taylor_mul h.lf h'.lf]
  convert sub_mem (mul_mem a.K_mem (mul_mem h.V h'.V))
    (mul_mem (scalar_mem w.ring j) (add_mem (mul_mem h.U h'.V) (mul_mem h.V h'.U))) using 1
  have hk := u.nk
  rw [K]
  field_simp
  linear_combination taylorAt f u.s * taylorAt p u.s * a.sq

theorem connect (a : ZeroFrame w j) (h : Normal w j f g) :
    Normal w j (deriv f - u.d.τ*g) (deriv g + u.d.τ*f) := by
  have ht := a.torsion
  have hd := contDiffAt_deriv h.nf
  have he := contDiffAt_deriv h.lf
  have hs := ZeroFrame.speed w
  have hk := u.nk
  refine ⟨hd.sub (ht.1.mul h.lf), he.add (ht.1.mul h.nf), ?_, ?_⟩
  · rw [Pi.sub_def, Pi.mul_def, taylor_sub hd (ht.1.mul h.lf), taylor_mul ht.1 h.lf,
      taylor_deriv]
    convert sub_mem (add_mem (w.stable _ h.U)
      (mul_mem (sub_mem (mul_mem (scalar_mem w.ring j) ht.2) hs) h.U))
      (mul_mem a.K_mem (mul_mem ht.2 h.V)) using 1
    rw [derivative_mul, P, K]
    field_simp
    ring
  · rw [Pi.add_def, Pi.sub_def, Pi.mul_def, Pi.mul_def,
      taylor_add he (ht.1.mul h.nf), taylor_sub hd (ht.1.mul h.lf),
      taylor_mul ht.1 h.lf, taylor_mul ht.1 h.nf, taylor_deriv, taylor_deriv]
    convert add_mem (w.stable _ h.V)
      (mul_mem (sub_mem hs (mul_mem (scalar_mem w.ring j) ht.2)) h.V) using 1
    simp only [div_eq_mul_inv, derivative_mul, map_add, derivative_C, laurentD.inv, P]
    field_simp
    linear_combination taylorAt u.d.τ u.s * taylorAt f u.s * u.k * a.sq

end Normal

end

end QS.ClockCurve.Curve
