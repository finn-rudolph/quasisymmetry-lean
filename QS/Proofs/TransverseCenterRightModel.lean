module

public import QS.Proofs.TransverseCenterSolver
public import QS.Proofs.TransverseCenterRightVariation
import QS.Lib.CertUnit
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Interpretation of the finite trial state over an arbitrary coefficient
field. Every velocity and pressure identity uses the no-carry guard in
the checked equality. The candidate itself can be interpreted without
any trust in the divisions used to construct it. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Right.Compute

open QS.Cert QS.PressurePlace QS.PressurePlace.SeriesJet
open QS.ParticularAlg.Fast.Branch.Signed.StarSeries PowerSeries

noncomputable section

variable {K : Type} [Field K] (u : ℕ → K)

theorem each {p : ℕ → Bool} {n : ℕ} (e : all p n = true) {i : ℕ} (hi : i < n) :
    p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (all p n && p n) = true at e
    rw [Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h
    · exact e.2
    exact ih e.1 h

theorem mono_small (n : ℕ) (hn : n < 256) : mono u n = u 0^n := by
  rcases n.eq_zero_or_pos with rfl|hp
  · rw [mono_zero,pow_zero]
  unfold mono
  rw [Finset.prod_eq_single_of_mem 0 (Finset.mem_range.mpr hp)]
  · simp [digit,Nat.mod_eq_of_lt hn]
  intro i _ hi
  have b : 256 ≤ 256^i := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 256) (Nat.one_le_iff_ne_zero.mpr hi)
  simp [digit,Nat.div_eq_of_lt (hn.trans_le b)]

theorem var_eval (i : ℕ) : (Value.raw (variableAt i)).eval u = u i := by
  change eval u [(1,256^i)] = _
  rw [eval_cons,eval_nil,mono_unit]
  simp

theorem factor_eval (n : ℕ) (hn : n ≤ 12) :
    (Value.raw (factor n)).eval u = (γ:K)^n*u 0^(n/2) := by
  change eval u [(Int.ofNat (γ^n),n/2)] = _
  rw [eval_cons,eval_nil,mono_small u _ (by omega)]
  simp

theorem weighted_eval (k : ℤ) (a : Value) (h : (weighted k a).ok = true) :
    (weighted k a).eval u = k*a.eval u := by
  rw [weighted,Value.mul_eval _ _ _ h,Value.const_eval]

theorem coord_eval (n i : ℕ) (hn : n ≤ 12) (e : (coord n i).ok = true) :
    (coord n i).eval u = (γ:K)^n*u 0^(n/2)*u i := by
  rw [coord,Value.mul_eval _ _ _ e,factor_eval _ _ hn,var_eval]

def trial (i : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n => (state i n).eval u / (γ:K)^n

theorem coeff_trial (i n : ℕ) :
    coeff n (trial u i) = (state i n).eval u / (γ:K)^n := by
  rw [trial,coeff_mk]

theorem center (i : ℕ) : coeff 0 (trial u i) = origin (u 3) (u 4) i := by
  rw [coeff_trial,pow_zero,div_one]
  change (start i 0).eval u = _
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 => simp [start,SeriesJet.const,origin,args,Value.const_eval]
  | 6 | _+7 => simp [start,origin,args,var_eval]

theorem empty (n i j : ℕ) (hi : 6 ≤ i) (hj : 0 < j) : expand n i j = Value.raw [] := by
  have z (a b c d e f : CPoly) : args a b c d e f [] [] i = [] := by
    match i with
    | 6 | _+7 => rfl
    | 0 | 1 | 2 | 3 | 4 | 5 => omega
  induction n with
  | zero =>
    change start i j = _
    cases j with
    | zero => omega
    | succ j =>
      match i with
      | 6 | _+7 => rfl
      | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | succ n ih =>
    change extend (expand n) (Nat.mul 2 (Nat.succ n)) i j = _
    have a : first i = [] := z _ _ _ _ _ _
    have b (m : ℕ) : solve (expand n) m i = [] := z _ _ _ _ _ _
    simp only [extend,a,b,ih]
    simp

variable [CharZero K]

theorem gamma_ne : (γ:K) ≠ 0 := by norm_num [γ]

theorem interpreted (i n : ℕ) : (state i n).eval u = (γ:K)^n*coeff n (trial u i) := by
  rw [coeff_trial,mul_div_cancel₀ _ (pow_ne_zero _ gamma_ne)]

theorem models (f : Formula) :
    Models u (γ:K) (SeriesJet.subst state f) (f.val (trial u)) :=
  Models.subst (fun i n _ => interpreted u i n) f

theorem velocity_ok (p : all fields 13 = true) (i : ℕ) (hi : i < 6) (n : ℕ) (hn : n ≤ 12) :
    coeff n ((velocity i).val (trial u)) = 32*n*coeff n (trial u i) := by
  have a : fields n = true := each p (by omega)
  obtain ⟨l,r,e⟩ := Value.equal_spec u (each a hi)
  rw [models u _ _ l,scale,Value.mul_eval _ _ _ r,Value.const_eval] at e
  have rr : (SeriesJet.euler (state i) n).ok = true :=
    (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp r).1).2
  rw [SeriesJet.euler,Value.mul_eval _ _ _ rr,Value.const_eval,interpreted] at e
  rw [show (Int.ofNat n : K) = (n:K) from Int.cast_natCast n] at e
  push_cast at e
  apply mul_left_cancel₀ (pow_ne_zero n (gamma_ne (K := K)))
  rw [e]
  ring

end
end QS.RankTransverse.V.Fast.Angle.Right.Compute
