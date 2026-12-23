module

public import QS.Proofs.AlgIsotropicArc
public import QS.Proofs.AlgIsotropicCheck
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Interpretation of the finite computations, following the jet comparisons in `AlgStarRead` and
`AlgStarInitial` at the tilted equilibrium. -/

@[expose] public section

namespace QS.Isotropic.Check

open ParticularAlg.Fast.Branch.Signed ParticularAlg.Fast.Branch.Signed.StarSeries
  Cert PressurePlace SeriesJet PowerSeries

noncomputable section

variable {K : Type} [Field K] [CharZero K]

def read (u : ℕ → K) (j : Jet) : PowerSeries K :=
  PowerSeries.mk fun n => (j n).eval u / (γ:K)^n

theorem unit : (γ:K) ≠ 0 := by unfold γ; norm_num

theorem read_spec (u : ℕ → K) (j : Jet) (n : ℕ) :
    (j n).eval u = (γ:K)^n * coeff n (read u j) := by
  rw [read,coeff_mk,mul_div_cancel₀ _ (pow_ne_zero _ unit)]

theorem read_models (u : ℕ → K) (j : Jet) : Models u γ j (read u j) :=
  fun n _ => read_spec u j n

omit [CharZero K] in
theorem euler_models {u : ℕ → K} {j : Jet} {f : PowerSeries K} (h : Models u γ j f) :
    Models u γ (SeriesJet.euler j) (NRow.euler f) := by
  intro n he
  rw [SeriesJet.euler,Value.mul_eval _ _ _ he,Value.const_eval,NRow.euler,coeff_mk]
  simp only [SeriesJet.euler,Value.mul,Bool.and_eq_true] at he
  rw [h n he.1.2,show (Int.ofNat n:K)=(n:K) from Int.cast_natCast n]
  ring

theorem all_spec {q : ℕ → Bool} {n : ℕ} (h : all q n = true) : ∀ i < n, q i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    change (all q n && q n) = true at h
    rw [Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi|rfl
    · exact ih h.1 i hi
    exact h.2

def points (p : Input K) : ℕ → K
  | 0 => U p
  | 1 => V p
  | 2 => p.d
  | _ => p.h

def series (p : Input K) (i : ℕ) := read (points p) (state i)

theorem field_spec (p : Input K) (h : all fields 19 = true)
    (i : ℕ) (hi : i < 6) (n : ℕ) (hn : n < 19) :
    coeff n ((velocity i).val (series p)) = 32*n*coeff n (series p i) := by
  have hh := all_spec (all_spec h n hn) i hi
  obtain ⟨ha,hb,e⟩ := Value.equal_spec (points p) hh
  have hm : Models (points p) γ (SeriesJet.subst state (velocity i)) ((velocity i).val (series p)) :=
    Models.subst (fun _ => read_models _ _) _
  rw [hm n ha,scale,Value.mul_eval _ _ _ hb,Value.const_eval] at e
  simp only [scale,Value.mul,Bool.and_eq_true] at hb
  rw [euler_models (read_models _ _) n hb.1.2,NRow.euler,coeff_mk] at e
  apply mul_left_cancel₀ (pow_ne_zero n (unit (K := K)))
  rw [e]
  unfold series
  push_cast
  ring

variable (p : Input K)

theorem low (i n j : ℕ) (h : state i n = Value.raw (variableAt j n)) :
    coeff n (series p i) = points p j := by
  rw [series,read,coeff_mk,h,Value.raw_eval,variableAt,eval_cons,eval_nil,add_zero]
  change ((↑((γ^n : ℕ) : ℤ) : K)*mono (points p) (256^j))/(γ:K)^n = _
  rw [mono_unit]
  push_cast
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ unit)

theorem unchanged (i : ℕ) (hi : 6 ≤ i) (n k : ℕ) :
    expand k i n = start i n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (bif Nat.beq n (4+2*k) then Value.raw (solve (expand k) (4+2*k) i)
      else expand k i n) = _
    by_cases hn : n = 4+2*k
    · subst n
      simp only [Nat.beq_refl,Bool.cond_true]
      have hv : Nat.beq (4+2*k) 0 = false := Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp (by omega))
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [Nat.add_comm 6]
      cases i with
      | zero => simp only [solve,args,show 0+6=6 from rfl,start,symbol,hv,Bool.cond_false]
      | succ i =>
        rw [show i+1+6=i+7 by omega]
        simp only [solve,args,start,symbol,hv,Bool.cond_false]
    rw [show Nat.beq n (4+2*k) = false from Bool.eq_false_iff.mpr (mt Nat.beq_eq.mp hn)]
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
      rw [low p 6 0 2 rfl]
      simp [points,Input.state,args]
    | succ i =>
      rw [show i+1+6=i+7 by omega,low p (i+7) 0 3 rfl]
      simp [points,Input.state,args]
  | succ n =>
    rw [series,read,coeff_mk,state,unchanged _ hi]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 6]
    cases i with
    | zero => simp [start,symbol,Value.raw_eval,Input.state,args]
    | succ i =>
      rw [show i+1+6=i+7 by omega]
      simp [start,symbol,Value.raw_eval,Input.state,args]

theorem center (i : ℕ) : coeff 0 (series p i) = origin p.d p.h i := by
  by_cases hi : 6 ≤ i
  · rw [constants p i hi]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Nat.add_comm 6]
    cases i <;> simp [Input.state,origin,args]
  have h : state i 0 = start i 0 := rfl
  rw [series,read,coeff_mk,h,pow_zero,div_one]
  interval_cases i <;> norm_num [origin,args,start,SeriesJet.const,Value.const_eval]

theorem trial (h : all fields 19 = true) : Trial p (series p) 19 :=
  ⟨center p,constants p,field_spec p h,low p 5 4 0 rfl,low p 1 6 1 rfl⟩

theorem symbol_center (i : ℕ) : coeff 0 (read (points p) (symbol i)) = points p i := by
  have he : symbol i 0 = Value.raw (variableAt i 0) := rfl
  rw [read,coeff_mk,he,Value.raw_eval,variableAt,eval_cons,eval_nil,add_zero]
  change ((↑((γ^0 : ℕ) : ℤ) : K)*mono (points p) (256^i))/(γ:K)^0 = _
  rw [mono_unit]
  push_cast
  ring

theorem compare_spec (e : Solution p) (a : Trial p (series p) 19)
    {n : ℕ} (hn : n < 19) {k : ℤ} {f : Formula} (h : compare n k f = true) :
    f.val (points p) = 0 := by
  obtain ⟨hl,hr,he⟩ := Value.equal_spec (points p) h
  have hR : Models (points p) γ (SeriesJet.subst state rForm) (rForm.val (series p)) :=
    Models.subst (fun _ => read_models _ _) _
  have hM : Models (points p) γ (SeriesJet.subst state mRate) (mRate.val (series p)) :=
    Models.subst (fun _ => read_models _ _) _
  have hL : Models (points p) γ residual _ := (euler_models hR).add (hM.mul hR).neg
  have hF : Models (points p) γ (SeriesJet.subst symbol f)
      (f.val (fun i => read (points p) (symbol i))) := Models.subst (fun _ => read_models _ _) _
  rw [scale,scale,Value.mul_eval _ _ _ hl,Value.mul_eval _ _ _ hr,Value.const_eval,
    Value.const_eval] at he
  simp only [scale,Value.mul,Bool.and_eq_true] at hl hr
  rw [hL n hl.1.2,e.residual a n hn,mul_zero,mul_zero,hF 0 hr.1.2,pow_zero,one_mul,
    val_center _ (symbol_center p)] at he
  apply (mul_eq_zero.mp he.symm).resolve_left
  change (↑((γ^n : ℕ) : ℤ) : K) ≠ 0
  push_cast
  exact pow_ne_zero _ unit

theorem rigid (ht : test = true) : Rigid := by
  intro K _ _ p e
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨⟨field,h4⟩,h10⟩,h16⟩,h18⟩ := ht
  have a := trial p field
  have u : U p = 0 := by
    by_contra hu
    have e4 := compare_spec p e a (by decide : 4 < 19) h4
    norm_num [fourth,sc,Formula.val,points,hu] at e4
    have hd : p.d = -9/4 := by linear_combination e4/4
    have e10 := compare_spec p e a (by decide : 10 < 19) h10
    norm_num [tenth,sc,Formula.val,points,hu,hd] at e10
    have e16 := compare_spec p e a (by decide : 16 < 19) h16
    norm_num [sixteenth,sc,Formula.val,points,hd,hu,e10] at e16
  have e18 := compare_spec p e a (by decide : 18 < 19) h18
  refine ⟨u,?_⟩
  by_contra hv
  norm_num [eighteenth,sc,Formula.val,points,u,hv] at e18

end
end QS.Isotropic.Check
