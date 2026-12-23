module

public import QS.Proofs.AlgFastRowsCompare
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! The first possible discrepancy is acted on by exactly the
same indicial matrix as in ParticularAlgVariation. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Symbols TrivSqZeroExt

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {b : Budget F} {n d : ℤ}
  {f g u v : F⸨X⸩} {a c : DualNumber F} {x : F} {L : Derivation ℂ F F}

theorem Bound.factor (h : Bound b n d f) (s : Stable b L) (k : ℕ) :
    Bound b n d ((k:F⸨X⸩)*f - delta L f) := by
  have he : Bound b n 0 (k:F⸨X⸩) := by simpa using int (F := F) (b := b) (n := n) (k:ℤ)
  rw [mul_comm]
  exact (h.mul₀ he).sub (h.diff s)

theorem factor_sub (L : Derivation ℂ F F) (k : ℕ) (f g : F⸨X⸩) :
    ((k:F⸨X⸩)*f - delta L f) - (k*g - delta L g) =
      k*(f-g) - delta L (f-g) := by
  ext i
  rw [coeff_sub, step_coeff, step_coeff, step_coeff, coeff_sub]
  simp only [shift,map_sub]
  ring

namespace Compare

theorem factor (h : Compare b n d f g a) (s : Stable b L) (hl : L a.fst = 0) (k : ℕ) :
    Compare b n d ((k:F⸨X⸩)*f - delta L f) (k*g - delta L g) (Fast.factor L n k a) := by
  refine ⟨h.hn,h.hd,h.model.factor s k,?_,?_,?_⟩
  · rw [factor_sub]
    exact h.error.factor s _
  · rw [step_coeff,shift,h.base,hl,Fast.factor,fst_pair]
    push_cast
    ring
  · rw [factor_sub, step_coeff,Fast.factor,snd_pair]
    convert (h.linear.shift_mem s (n-k)).neg using 1
    simp only [shift,map_sub]
    ring

theorem jet (hv : Compare b n d u v (pair 1 x)) (h : Compare b n d f g a)
    (s : Stable b L) (hl : L a.fst = 0) (k : ℕ) :
    Compare b n d (step L u k f) (step L v k g) (jetD L n x k a) :=
  hv.mul (h.factor s hl k)

variable {y z : ℕ → F⸨X⸩} {j : ℕ → DualNumber F}

theorem monomial {m : ℕ} (hn : 0 < n) (hd : 0 < d) (hm : m < 256^39)
    (hy : ∀ i, Compare b n d (y i) (z i) (j i)) :
    Compare b n d (mono y m) (mono z m) (mono j m) := by
  rw [mono_eq_prod_lt _ hm, mono_eq_prod_lt _ hm, mono_eq_prod_lt _ hm]
  suffices ∀ k, Compare b n d (∏ i ∈ Finset.range k, y i ^ digit m i)
      (∏ i ∈ Finset.range k, z i ^ digit m i) (∏ i ∈ Finset.range k, j i ^ digit m i) from
    this 39
  intro k
  induction k with
  | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact one hn hd
  | succ k ih =>
    simp only [Finset.prod_range_succ]
    exact ih.mul ((hy k).pow _)

theorem row {p : CPoly} {k : ℕ} (hn : 0 < n) (hd : 0 < d) (hp : fits k p = true)
    (hy : ∀ i, Compare b n d (y i) (z i) (j i)) :
    Compare b n d (norm k y p) (norm k z p) (Cert.eval j (top k p)) := by
  induction p with
  | nil => simp only [norm,show top k [] = [] from rfl,eval_nil]; exact zero hn hd
  | cons t p ih =>
    simp only [fits,Bool.and_eq_true,Nat.blt_eq,decide_eq_true_eq] at hp
    have h := (int hn hd t.1).mul (monomial hn hd hp.1.1 hy)
    rw [norm,norm,show top k (t :: p) =
      (bif decide (gap k t.2 = 0) then t :: top k p else top k p) from rfl]
    rcases hp.1.2.eq_or_lt with he|he
    · simp only [← he,mon_zero,one_mul,decide_true,Bool.cond_true,eval_cons]
      exact h.add (ih hp.2)
    · rw [decide_eq_false he.ne',Bool.cond_false]
      have hh := ((Compare.z hn hd he).mul h).add (ih hp.2)
      rw [zero_mul,zero_add] at hh
      exact hh

end Compare

end

end QS.ParticularAlg.Fast.Rows
