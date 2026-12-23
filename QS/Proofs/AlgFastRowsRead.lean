module

public import QS.Proofs.AlgFastRowsTable
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Read the finite model and the two checked M coefficients at
the actual values in the coefficient field. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert ActiveClock Packed RowLift Symbols

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ} {w : Frame p s F}

structure Seed (w : Frame p s F) : Prop where
  tilt : Scalar (w.X.coeff 1)
  nonzero : w.X.coeff 1 ≠ 0
  speed : w.V.coeff 1 = 0
  spin : Scalar (w.U.coeff 1)
  second : Scalar (w.V.coeff 2)
  slopes : Slopes w.L (w.U.coeff 3) (w.U.coeff 4)

namespace Code

def budget (w : Frame p s F) := Budget.top (w.U.coeff 3) (w.U.coeff 4)

def read (w : Frame p s F) : ℕ → F
  | 0 => 1
  | 1 => w.U.coeff 3 / 2310
  | 2 => w.U.coeff 4
  | 4 => w.X.coeff 1
  | 5 => w.U.coeff 1
  | 6 => algebraMap ℂ F (constants p s 2)
  | i => algebraMap ℂ F (constants p s i)

def table (w : Frame p s F) : Triple F :=
  let z := atZ (read w)
  ⟨val z xTable, val z vTable, val z uTable⟩

theorem values (h : Seed w) : Values high (budget w) (read w) := by
  constructor
  · rfl
  · have hr := (Deg.left (R := w.U.coeff 3) (H := w.U.coeff 4)).scale (2310:ℂ)⁻¹
    rw [map_inv₀,map_ofNat,mul_comm,← div_eq_mul_inv] at hr
    exact hr
  · exact Deg.right
  · intro i hi
    have he : Scalar (read w i) := by
      match i with
      | 0 | 1 | 2 => omega
      | 4 => exact h.tilt
      | 5 => exact h.spin
      | 3 | 6 | _+7 => exact ⟨_,rfl⟩
    obtain ⟨c,hc⟩ := he
    rw [← hc]
    exact .scalar _ _

theorem atOrder_eval (y : ℕ → F) (r : CPoly) (k : ℕ) :
    (Cert.eval (atZ y) r).coeff k = Cert.eval y (atOrder k r) := by
  induction r with
  | nil => rw [show atOrder k [] = [] from rfl,eval_nil,eval_nil,coeff_zero]
  | cons t r ih =>
    rw [show atOrder k (t::r) =
      (bif Nat.beq (digit t.2 0) k then t :: atOrder k r else atOrder k r) from rfl,
      eval_cons,coeff_add,term_atZ,ih]
    cases he : Nat.beq (digit t.2 0) k with
    | false =>
      have ne : k ≠ digit t.2 0 := fun h => by rw [h,Nat.beq_refl] at he; contradiction
      rw [Bool.cond_false,coeff_single_of_ne (by omega : (k:ℤ) ≠ digit t.2 0),zero_add]
    | true =>
      rw [Bool.cond_true,Nat.eq_of_beq_eq_true he,coeff_single_same,eval_cons]

theorem val_coeff {q : Packed} (k : ℕ) (y : ℕ → F) :
    (val (atZ y) q).coeff k = Cert.eval y (atOrder k q.terms) :=
  atOrder_eval y _ k

theorem empty {q : Packed} {k : ℕ} (he : atOrder k q.terms = []) (y : ℕ → F) :
    (val (atZ y) q).coeff k = 0 := by rw [val_coeff,he,eval_nil]

omit [Algebra ℂ F] in
private theorem short (y : ℕ → F) {m : ℕ} (hm : m < 256^6) :
    mono y m = y 0 ^ digit m 0 * y 1 ^ digit m 1 * y 2 ^ digit m 2 *
      y 3 ^ digit m 3 * y 4 ^ digit m 4 * y 5 ^ digit m 5 := by
  rw [mono_eq_prod_lt _ hm]
  simp only [Finset.prod_range_succ,Finset.range_zero,Finset.prod_empty,one_mul]

theorem center (w : Frame p s F) :
    (table w).X.coeff 0 = 0 ∧ (table w).V.coeff 0 = 1 ∧ (table w).U.coeff 0 = 0 := by
  refine ⟨empty (q := xTable) (k := 0) (by decide +kernel) _, ?_,
    empty (q := uTable) (k := 0) (by decide +kernel) _⟩
  have he : atOrder 0 vTable.terms = [(1,0)] := by decide +kernel
  change (val (atZ (read w)) vTable).coeff ((0:ℕ):ℤ) = _
  rw [val_coeff,he]
  simp [mono_zero]

theorem tilt (w : Frame p s F) : (table w).X.coeff 1 = w.X.coeff 1 := by
  have he : atOrder 1 xTable.terms = [(1,1+256^4)] := by decide +kernel
  change (val (atZ (read w)) xTable).coeff ((1:ℕ):ℤ) = _
  rw [val_coeff,he,eval_cons,short _ (by decide)]
  norm_num [digit,read]

theorem spins (w : Frame p s F) :
    (table w).U.coeff 1 = w.U.coeff 1 ∧ (table w).U.coeff 3 = w.U.coeff 3 ∧
    (table w).U.coeff 4 = w.U.coeff 4 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have h₁ : atOrder 1 uTable.terms = [(1,1+256^5)] := by decide +kernel
  have h₃ : atOrder 3 uTable.terms = [(2310,3+256)] := by decide +kernel
  have h₄ : atOrder 4 uTable.terms = [(1,4+256^2)] := by decide +kernel
  refine ⟨?_,?_,?_⟩
  · change (val (atZ (read w)) uTable).coeff ((1:ℕ):ℤ) = _
    rw [val_coeff,h₁,eval_cons,short _ (by decide)]
    norm_num [digit,read]
  · change (val (atZ (read w)) uTable).coeff ((3:ℕ):ℤ) = _
    rw [val_coeff,h₃,eval_cons,short _ (by decide)]
    norm_num [digit,read]
    ring
  · change (val (atZ (read w)) uTable).coeff ((4:ℕ):ℤ) = _
    rw [val_coeff,h₄,eval_cons,short _ (by decide)]
    norm_num [digit,read]

theorem eight (w : Frame p s F) :
    val (read w) m8 = 4096 * 12 *
    (36*w.X.coeff 1*w.U.coeff 3^2 - 12*w.U.coeff 3*w.U.coeff 4) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simp only [m8,raw,val,eval_sumAll,sumEval_cons,sumEval_nil,eval_cons,eval_nil,entry]
  rw [short _ (by decide),short _ (by decide)]
  norm_num [digit,read]
  ring

theorem fourteen (w : Frame p s F) :
    val (read w) m14 = 4096 * 12 *
    (-34*w.X.coeff 1*w.U.coeff 3^4 + 14*w.U.coeff 3^3*w.U.coeff 4) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simp only [m14,raw,val,eval_sumAll,sumEval_cons,sumEval_nil,eval_cons,eval_nil,entry]
  rw [short _ (by decide),short _ (by decide)]
  norm_num [digit,read]
  ring

end Code

end

end QS.ParticularAlg.Fast.Rows
