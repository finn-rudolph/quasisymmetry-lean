module

public import QS.Proofs.AlgStarCompute
import QS.Lib.CertSum
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! Interpretation of the finite checks. The integer solver is used
only to produce candidates. Every comparison below uses the equations
of the unsolved system and the actual prescribed low slots. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute

open Cert PressurePlace SeriesJet PowerSeries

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

theorem of_equal {u : ℕ → K} {j k : Jet} {f g : PowerSeries K}
    (a : Models u γ j f) (b : Models u γ k g) (n : ℕ)
    (h : (j n).equal (k n) = true) : coeff n f = coeff n g := by
  obtain ⟨ha,hb,e⟩ := Value.equal_spec u h
  rw [a _ ha,b _ hb] at e
  exact mul_left_cancel₀ (pow_ne_zero _ unit) e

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

def points (p : Input K) := values p.slots p.d p.h
def series (p : Input K) (i : ℕ) := read (points p) (state i)

theorem check_spec (h : check 23 = true) (n : ℕ) (hn : n < 23) :
    (fields n = true ∧ pressure n = true) ∧ transport n = true := by
  have hc := all_spec h n hn
  simpa only [Bool.and_eq_true] using hc

theorem field_spec (p : Input K) (h : check 23 = true)
    (i : ℕ) (hi : i < 6) (n : ℕ) (hn : n < 23) :
    coeff n ((velocity i).val (series p)) = 32*n*coeff n (series p i) := by
  have hh := all_spec (check_spec h n hn).1.1 i hi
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

def F (p : Input K) := read (points p) (residual 0 16)
def G (p : Input K) := read (points p) (residual 12 480)

theorem pressure_spec (p : Input K) (h : check 23 = true) (n : ℕ) (hn : n < 23) :
    let W := rForm.val (series p) - F p
    (n:K)*coeff n W = coeff n (mRate.val (series p)*W) := by
  have hm : Models (points p) γ modelW (rForm.val (series p) - F p) := by
    rw [sub_eq_add_neg]
    exact (Models.subst (v := state) (fun _ => read_models _ _) rForm).add
      (read_models _ _).neg
  have hr : Models (points p) γ (SeriesJet.subst state mRate) (mRate.val (series p)) :=
    Models.subst (fun _ => read_models _ _) _
  have e := of_equal (euler_models hm) (hr.mul hm) n (check_spec h n hn).1.2
  rw [NRow.euler,coeff_mk] at e
  exact e

theorem transport_spec (p : Input K) (h : check 23 = true) (n : ℕ) (hn : n < 23) :
    (n:K)*coeff n (nForm.val (series p)) =
      coeff n (nRate.val (series p)*nForm.val (series p)) + coeff n (G p) := by
  have hn' : Models (points p) γ modelN (nForm.val (series p)) :=
    Models.subst (v := state) (fun _ => read_models _ _) _
  have hr : Models (points p) γ (SeriesJet.subst state nRate) (nRate.val (series p)) :=
    Models.subst (fun _ => read_models _ _) _
  have e := of_equal (euler_models hn') ((hr.mul hn').add (read_models _ _)) n
    (check_spec h n hn).2
  rw [NRow.euler,coeff_mk,map_add] at e
  exact e

omit [CharZero K] in
theorem times_eval (u : ℕ → K) (z : ℤ) (p : CPoly) :
    Cert.eval u (times z p) = z*Cert.eval u p := by
  rw [times,eval_shiftP,mono_zero,mul_one]
  intro t _ i
  rw [digit_zero_left,zero_add]
  exact digit_lt _ _

theorem pole_spec (p : Input K) (h : pole = true)
    (hz : coeff 12 (rForm.val (series p)) = 0) : Cert.eval (points p) wRow = 0 := by
  obtain ⟨hd,_,e⟩ := Value.equal_spec (points p) h
  have hm : Models (points p) γ modelM (rForm.val (series p)) :=
    Models.subst (v := state) (fun _ => read_models _ _) _
  rw [scale,Value.mul_eval _ _ _ hd,Value.raw_eval,times_eval] at e
  simp only [scale,Value.mul,Bool.and_eq_true] at hd
  rw [hm 12 hd.1.2,hz,mul_zero,mul_zero] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by norm_num [γ,Nat.mul,Nat.pow])

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries.Compute
