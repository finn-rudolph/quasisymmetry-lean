module

public import QS.Lib.LargeTiltEndpointTrial
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-!
Interpret the two jet checks over an arbitrary characteristic-zero field.
The equations and free coefficients identify a checked jet with the
input series through its cutoff. Consequently each checked pressure
coefficient must vanish.
-/

@[expose] public section

namespace QS.LargeTilt.Endpoint

open Cert ActiveClock ActiveClock.Packed Series PowerSeries

noncomputable section

variable {K : Type} [Field K] {r : Seed K} {z : Axis → PowerSeries K}

structure Arc (r : Seed K) (z : Axis → PowerSeries K) : Prop where
  valid : Valid r
  slots : Matches r z
  flow : ∀ i, Flow z i
  row : Form.residual.val z = 0

def read (r : Seed K) (p : Trial) (i : Axis) : PowerSeries K :=
  mk fun n => eval r.vars (p i n) / (scale : K)^n

variable {p : Trial} {n N : ℕ} {zeroA : Bool}

theorem initial (zeroA : Bool) (N : ℕ) (i : Axis) :
    trial zeroA N i 0 = start i 0 := by
  induction N with
  | zero => rfl
  | succ N ih => exact ih

theorem center (r : Seed K) (zeroA : Bool) (N : ℕ) (i : Axis) :
    constantCoeff (read r (trial zeroA N) i) = r.base i := by
  rw [← coeff_zero_eq_constantCoeff,read,coeff_mk,initial,pow_zero,div_one]
  cases i <;> simp only [Seed.base,start,variableAt,eval_cons,mono_unit,mono_zero,Seed.vars,eval_nil] <;> simp

theorem variable_spec (r : Seed K) (i n : ℕ) :
    Gives r.vars (raw (variableAt i n)) (r.vars i * (scale : K)^n) := by
  intro _
  rw [val,raw,variableAt,eval_cons,mono_unit,eval_nil,add_zero]
  change ((↑((scale^n : ℕ) : ℤ) : K)*r.vars i) = _
  push_cast
  ring

theorem first_spec (r : Seed K) (h : zeroA = true → r.A = 0) :
    Gives r.vars (raw (bif zeroA then [] else sc 2 (variableAt 0 2)))
      (2*r.A*(scale : K)^2) := by
  intro _
  cases zeroA with
  | true => simp [val,raw,h rfl]
  | false =>
    change eval r.vars [(2 * ((scale^2 : ℕ) : ℤ),256^0)] = _
    rw [eval_cons,mono_unit,eval_nil,Seed.vars]
    push_cast
    ring

variable [CharZero K]

theorem scale_ne (n : ℕ) : (scale : K)^n ≠ 0 :=
  pow_ne_zero n (Nat.cast_ne_zero.mpr (by decide))

theorem fits (r : Seed K) (p : Trial) (i : Axis) :
    Jet.Fits r.vars scale (jets p i) (read r p i) := by
  intro n _
  rw [read,coeff_mk,div_mul_cancel₀ _ (scale_ne _)]
  rfl

theorem flow (g : Valid r) (test : through p N = true) (hn : n ≤ N) :
    Flow (read r p) n := by
  intro i
  have t := List.all_eq_true.mp (List.all_eq_true.mp test n (List.mem_range.mpr
    (Nat.lt_succ_of_le hn))) i (by cases i <;> simp [axes])
  have m : Gives r.vars (Jet.num (mass i*n) 0) ((mass i : K)*n) := by
    simpa only [coeff_zero_eq_constantCoeff, map_mul, map_natCast, pow_zero, mul_one, Nat.cast_mul]
      using Jet.fits_num r.vars (scale : K) (mass i*n) 0
  have e := Jet.eq_of_check (m.mul (fits r p i n))
    ((Packed.num r.vars (-2)).mul (normal_spec g (Jet.fits_run (fits r p) (Form.rhs i) n))) t
  rw [Int.cast_neg,Int.cast_ofNat,← mul_assoc,← mul_assoc] at e
  exact mul_right_cancel₀ (scale_ne _) e

theorem matched (g : Valid r) (h : zeroA = true → r.A = 0)
    (test : anchors (trial zeroA N) zeroA = true) :
    Matches r (read r (trial zeroA N)) := by
  simp only [anchors,Bool.and_eq_true] at test
  obtain ⟨⟨⟨hp,hb⟩,ht⟩,hw⟩ := test
  let f := fun i n => fits r (trial zeroA N) i n
  have j : Gives r.vars (v 6) r.j := Packed.var r.vars 6
  refine ⟨center r zeroA N,?_,?_,?_,?_⟩
  · have e := Jet.eq_of_check (normal_spec g ((f .u 2).add (j.mul (f .v 2)))) (first_spec r h) hp
    rw [← mul_assoc,← add_mul] at e
    exact mul_right_cancel₀ (scale_ne _) e
  · have e := Jet.eq_of_check (normal_spec g (j.neg.mul (f .s 3))) (variable_spec r 1 3) hb
    rw [← mul_assoc] at e
    exact mul_right_cancel₀ (scale_ne _) e
  · have e := Jet.eq_of_check (normal_spec g ((f .u 6).add (j.mul (f .v 6)).neg))
      (variable_spec r 2 6) ht
    rw [← mul_assoc,← sub_eq_add_neg,← sub_mul] at e
    exact mul_right_cancel₀ (scale_ne _) e
  exact mul_right_cancel₀ (scale_ne _) (Jet.eq_of_check (f .w 6) (variable_spec r 3 6) hw)

theorem Arc.vanish (a : Arc r z) (h : zeroA = true → r.A = 0)
    (test : checked (trial zeroA N) zeroA N = true) (hn : n ≤ N) :
    Gives r.vars (Endpoint.row (trial zeroA N) n) 0 := by
  rw [checked,Bool.and_eq_true] at test
  have ht := matched a.valid h test.1
  have hz := pressure_eq a.valid a.slots ht (fun i _ => a.flow i)
    (fun _ hi => Endpoint.flow a.valid test.2 (hi.trans hn)) a.row
  have e := normal_spec a.valid (Jet.fits_run (fits r (trial zeroA N)) Form.residual n)
  rw [hz,zero_mul] at e
  exact e

end
end QS.LargeTilt.Endpoint
