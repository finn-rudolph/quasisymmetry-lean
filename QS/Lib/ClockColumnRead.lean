module

public import QS.Lib.ClockColumnFace
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! A coefficient functional on a window with no products of deviations
can be evaluated by a one-variable test. In particular it can be used
with the same normalized equations and row readers at different rates. -/

@[expose] public section

namespace QS.ClockExclusion.Column

open Site Site.Fibre Site.Fibre.Watch Support
open Expansion (World entry)
open Station Cert PressurePlace PowerSeries

noncomputable section

variable {i k : ℕ} {n : ℤ} {s : Probe i n} {M : Type} [Field M]
  {x y : World M} {b d : PowerSeries M}

/-- The test variable in b has degree one at the selected log derivative. -/
def Line (s : Probe i n) (k : ℕ) (x : World M) (b : PowerSeries M) :=
  Var s k x (constantCoeff b) (coeff 1 b)

theorem Line.const (s : Probe i n) (k : ℕ) (A : M) :
    Line s k (Support.scalar A) (C A) := by
  simpa only [Line,constantCoeff_C,coeff_C,one_ne_zero,ite_false] using Var.const s k A

theorem Line.one (s : Probe i n) (k : ℕ) : Line s k (1 : World M) 1 := by
  simpa only [map_one] using Line.const s k (1:M)

theorem Line.int (s : Probe i n) (k : ℕ) (z : ℤ) :
    Line s k (z : World M) z := by
  simpa only [map_intCast] using Line.const s k (z:M)

theorem Line.add (h : Line s k x b) (g : Line s k y d) : Line s k (x+y) (b+d) := by
  rw [Line,map_add,map_add]
  exact Var.add h g

variable [CharZero M]

theorem Line.mul (h : Line s k x b) (g : Line s k y d) : Line s k (x*y) (b*d) := by
  rw [Line,map_mul,coeff_one_mul]
  convert Var.mul h g using 1
  ring

theorem Line.pow (h : Line s k x b) (l : ℕ) : Line s k (x^l) (b^l) := by
  induction l with
  | zero => rw [pow_zero,pow_zero];exact .one _ _
  | succ l ih => rw [pow_succ,pow_succ];exact ih.mul h

variable {z : ℕ → World M} {t : ℕ → PowerSeries M}

theorem line_mono (h : ∀ j, used j → Line s k (z j) (t j))
    {w : ℤ} {m : ℕ} (hm : valid w m = true) : Line s k (mono z m) (mono t m) := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at hm
  rw [bounded_mono _ hm.1.1,bounded_mono _ hm.1.1]
  suffices ∀ l ≤ 39, Line s k (∏ j ∈ Finset.range l, z j ^ digit m j)
      (∏ j ∈ Finset.range l, t j ^ digit m j) from this 39 le_rfl
  intro l hl
  induction l with
  | zero => simp only [Finset.range_zero,Finset.prod_empty];exact .one _ _
  | succ l ih =>
    rw [Finset.prod_range_succ,Finset.prod_range_succ]
    apply (ih (by omega)).mul
    rcases hm.2 l hl with he|he
    · rw [he,pow_zero,pow_zero];exact .one _ _
    exact (h l he).pow _

theorem line_eval (h : ∀ j, used j → Line s k (z j) (t j))
    {w : ℤ} {q : CPoly} (hv : q.all (fun e => valid w e.2) = true) :
    Line s k (eval z (change q)) (eval t (change q)) := by
  induction q with
  | nil =>
    rw [change,List.map_nil,eval_nil,eval_nil]
    simpa only [map_zero] using Line.const s k (0:M)
  | cons v q ih =>
    rw [List.all_cons,Bool.and_eq_true] at hv
    rw [change,List.map_cons,eval_cons,eval_cons]
    exact ((Line.int _ _ _).mul (line_mono h hv.1)).add (ih hv.2)

variable {u : Site} {f : u.Fibre} {p : f.Watch} {a : p.Pair M} {c : Chart a}

theorem read (h : ∀ j, used j → Line s k (coord c j) (t j))
    {w : ℤ} {q : CPoly} {F : Formula} (hv : Station.ok w q F = true) :
    entry (eval (Harmonic.inputs c.y) q) i n k =
      rate a ^ w * coeff 1 (eval t (Station.change q)) := by
  rw [face c hv,read_scale]
  rw [Station.ok,Bool.and_eq_true] at hv
  exact congrArg (_ * ·) (Var.read (line_eval h hv.1))

end
end QS.ClockExclusion.Column
