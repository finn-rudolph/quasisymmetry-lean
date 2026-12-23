module

public import QS.Proofs.AlgStarRead
public import QS.Proofs.AlgStarUnique
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! Initial data of the comparison series and readout of the integer
residuals. The only divisions used here are by positive integers. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute

open Cert PressurePlace SeriesJet PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K] (p : Input K)

theorem low (i n j : ℕ) (h : state i n = Value.raw (variableAt j n)) :
    coeff n (series p i) = points p j := by
  rw [series,read,coeff_mk,h,Value.raw_eval,variableAt,eval_cons,eval_nil,add_zero]
  change ((↑((γ^n : ℕ) : ℤ) : K)*mono (points p) (256^j))/(γ:K)^n = _
  rw [mono_unit]
  push_cast
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ unit)

theorem slow :
    coeff 2 (series p 0) = p.slots.x ∧ coeff 2 (series p 5) = p.slots.y ∧
    coeff 2 (series p 4) = p.slots.b :=
  ⟨low p 0 2 0 rfl,low p 5 2 1 rfl,low p 4 2 2 rfl⟩

theorem fast :
    coeff 4 (series p 1) = p.slots.v ∧ coeff 4 (series p 2) = p.slots.a :=
  ⟨low p 1 4 3 rfl,low p 2 4 4 rfl⟩

theorem unchanged (i : ℕ) (hi : 6 ≤ i) (n k : ℕ) :
    expand k i n = start i n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (bif Nat.beq n (2*(k+1)) then Value.raw (solve (expand k) (2*(k+1)) i)
      else expand k i n) = _
    by_cases hn : n = 2*(k+1)
    · subst n
      simp only [Nat.beq_refl,Bool.cond_true]
      have hv : Nat.beq (2*(k+1)) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp (by omega))
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm 6]
      cases i with
      | zero => simp only [solve,args,show 0+6=6 from rfl,start,hv,Bool.cond_false]
      | succ i =>
        rw [show i+1+6=i+7 by omega]
        simp only [solve,args,start,hv,Bool.cond_false]
    rw [show Nat.beq n (2*(k+1)) = false from Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hn)]
    exact ih

theorem constants (i : ℕ) (hi : 6 ≤ i) : series p i = p.state i := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 6]
    cases i with
    | zero =>
      rw [low p 6 0 5 rfl]
      simp [points,values,Input.state,args]
    | succ i =>
      rw [show i+1+6=i+7 by omega,low p (i+7) 0 6 rfl]
      simp [points,values,Input.state,args]
  | succ n =>
    rw [series,read,coeff_mk,state,unchanged _ hi]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 6]
    cases i with
    | zero => simp [start,Value.raw_eval,Input.state,args]
    | succ i =>
      rw [show i+1+6=i+7 by omega]
      simp [start,Value.raw_eval,Input.state,args]

theorem center (g : p.Center) (i : ℕ) : coeff 0 (series p i) = origin p.d p.h i := by
  by_cases hi : 6 ≤ i
  · rw [constants p i hi,g.at_origin]
  have h : state i 0 = start i 0 := rfl
  rw [series,read,coeff_mk,h,pow_zero,div_one]
  interval_cases i <;> norm_num [origin,args,start,SeriesJet.const,Value.const_eval]

omit [CharZero K] in
theorem F_four : coeff 4 (F p) = 0 := by
  rw [F,read,coeff_mk]
  change Cert.eval (points p) [] / _ = 0
  rw [eval_nil,zero_div]

omit [CharZero K] in
theorem F_twelve : coeff 12 (F p) = 0 := by
  rw [F,read,coeff_mk]
  change Cert.eval (points p) [] / _ = 0
  rw [eval_nil,zero_div]

theorem residual_nonzero :
    all (fun i => Nat.blt 0 (Nat.div (Nat.mul 16 (Nat.pow γ (2*i))) (denominator i)) &&
      Nat.blt 0 (Nat.div (Nat.mul 480 (Nat.pow γ (2*i))) (denominator (12+i)))) 12 = true := by
  decide +kernel

theorem row_zero (j m i : ℕ)
    (hu : 0 < Nat.div (Nat.mul m (Nat.pow γ (2*i))) (denominator (j+i)))
    (h : coeff (2*i) (read (points p) (residual j m)) = 0) :
    Cert.eval (points p) (residualRow (j+i)) = 0 := by
  rw [read,coeff_mk] at h
  have he := (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ unit)
  change (Value.raw (bif Nat.beq ((2*i)%2) 0 then times
    (Int.ofNat (Nat.div (Nat.mul m (Nat.pow γ (2*i))) (denominator (j+(2*i)/2))))
    (residualRow (j+(2*i)/2)) else [])).eval (points p) = 0 at he
  rw [show 2*i%2=0 by omega,show 2*i/2=i by omega,Nat.beq_refl,Bool.cond_true,
    Value.raw_eval,times_eval] at he
  refine (mul_eq_zero.mp he).resolve_left ?_
  exact Int.cast_ne_zero.mpr (Int.ofNat_ne_zero.mpr hu.ne')

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute
