module

public import QS.Lib.IndependentClockExclusionSquare
import QS.Lib.CertSum

/-! The selected low digits give the actual power series coefficients
of the three normalized rows. -/

@[expose] public section

namespace QS.ClockExclusion.Square

open Cert PressurePlace PressurePlace.Face PowerSeries

noncomputable section

variable {K : Type*} [Field K]

def insert (y : ℕ → K) (i : ℕ) := C (y i) * (if i = 16 then X else 1)

def atRow (y : ℕ → K) (q : CPoly) (k : ℕ) :=
  coeff k (eval (fun i => (model i).val (insert y)) q)

theorem insert_mono (y : ℕ → K) (m : ℕ) :
    mono (insert y) m = C (mono y m)*X^digit m 16 := by
  let n := m + 17
  have h : m ≤ n := by unfold n;omega
  rw [mono_eq_prod _ h,mono_eq_prod _ h,map_prod]
  simp only [insert,mul_pow,map_pow,Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single 16]
  · simp
  · intro i _ hi
    rw [ite_eq_right hi,one_pow]
  intro h₀
  have : 16 ∈ Finset.range n := Finset.mem_range.mpr (by unfold n;omega)
  exact (h₀ this).elim

theorem selected (y : ℕ → K) (k : ℕ) (q : CPoly) :
    coeff k (eval (insert y) q) =
      eval y (q.filter (fun v => decide (digit v.2 16 = k))) := by
  induction q with
  | nil => simp [eval_nil]
  | cons v q ih =>
    rw [eval_cons,map_add,coeff_intCast_mul,insert_mono,coeff_C_mul_X_pow,ih,List.filter_cons]
    by_cases h : digit v.2 16 = k
    · simp [h,eval_cons]
    simp [h,Ne.symm h]

theorem read {q : CPoly} {y : ℕ → K} {f : Formula} {k : ℕ}
    (h : agrees k q f = true) (hy : y 16 = 1) : atRow y q k = f.val y := by
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [atRow,← val_substitute _ _ h.1.1.1,← Formula.eval_poly _ h.1.1.2,selected,
    ← slice,h.2,Formula.eval_poly _ h.1.2,Formula.val,val_power,z,Formula.val,hy,one_pow,one_mul]

end
end QS.ClockExclusion.Square
