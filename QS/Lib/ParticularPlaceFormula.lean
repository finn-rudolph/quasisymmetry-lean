module

public import QS.Lib.ParticularPlaceGerm
public import QS.Lib.CertCheck
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Checking factored identities against integer polynomial tables and
transporting them to the Laurent field. -/

@[expose] public section

namespace QS.PressurePlace

open Cert Pressure
open scoped ContDiff LaurentSeries

inductive Formula where
  | c (z : ℤ)
  | x (i : ℕ)
  | add (a b : Formula)
  | mul (a b : Formula)

namespace Formula

noncomputable section

def val {R : Type*} [CommRing R] (u : ℕ → R) : Formula → R
  | .c z => z
  | .x i => u i
  | .add a b => val u a + val u b
  | .mul a b => val u a * val u b

def poly : Formula → CPoly
  | .c z => [(z, 0)]
  | .x i => [(1, 256 ^ i)]
  | .add a b => addP a.poly b.poly
  | .mul a b => mulP a.poly b.poly

def safe : Formula → Bool
  | .c _ | .x _ => true
  | .add a b => a.safe && b.safe
  | .mul a b => a.safe && b.safe && noCarry (orAll a.poly) (orAll b.poly)

theorem eval_poly {R : Type*} [CommRing R] (u : ℕ → R)
    {e : Formula} (h : e.safe = true) : eval u e.poly = e.val u := by
  induction e with
  | c z => simp [poly, val, mono_zero]
  | x i => simp [poly, val, mono_unit]
  | add a b ia ib =>
    simp only [safe, Bool.and_eq_true] at h
    rw [poly, eval_addP, ia h.1, ib h.2, val]
  | mul a b ia ib =>
    simp only [safe, Bool.and_eq_true] at h
    rw [poly, eval_mulP _ _ _ h.2, ia h.1.1, ib h.1.2, val]

theorem transfer {u : ℕ → ℝ → ℝ} {s : ℝ} (hu : ∀ i, ContDiffAt ℝ ∞ (u i) s) (e : Formula) :
    ContDiffAt ℝ ∞ (fun l => e.val fun i => u i l) s ∧
      taylorAt (fun l => e.val fun i => u i l) s = e.val (fun i => taylorAt (u i) s) := by
  induction e with
  | c z =>
    simp only [val, taylor_const, Complex.ofReal_intCast, map_intCast]
    exact ⟨contDiffAt_const, trivial⟩
  | x i => exact ⟨hu i, rfl⟩
  | add a b ia ib =>
    refine ⟨ia.1.add ib.1, ?_⟩
    simp only [val, taylor_add ia.1 ib.1, ia.2, ib.2]
  | mul a b ia ib =>
    refine ⟨ia.1.mul ib.1, ?_⟩
    simp only [val, taylor_mul ia.1 ib.1, ia.2, ib.2]

end

end Formula

end QS.PressurePlace
