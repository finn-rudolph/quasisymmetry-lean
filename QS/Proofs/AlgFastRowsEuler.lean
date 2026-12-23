module

public import QS.Proofs.AlgFastRowsCompiler
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Euler differentiation on the two highest parts. Since a nonzero
L raises the weight by three, the packed computation uses only the
ordinary Euler operator. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

def eulerTerms (k : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ r => bif Nat.beq k (digit t.2 0) then r
      else (Int.mul (Int.sub k (digit t.2 0)) t.1,t.2) :: r) p

def euler (k : ℕ) (p : Packed) : Packed := ⟨eulerTerms k p.terms,p.ok⟩

def jets (v f : Packed) : ℕ → Packed
  | 0 => f
  | k+1 => timesCut high v (euler (k+1) (jets v f k))

variable {F : Type} [Field F] [Algebra ℂ F] {R H : F} {y : ℕ → F}
  {p : Packed} {f : F⸨X⸩} {L : Derivation ℂ F F}

theorem euler_coeff (y : ℕ → F) (k : ℕ) (p : CPoly) (i : ℤ) :
    (Cert.eval (atZ y) (eulerTerms k p)).coeff i =
    ((k:F)-(i:F)) * (Cert.eval (atZ y) p).coeff i := by
  induction p with
  | nil => rw [show eulerTerms k [] = [] from rfl,eval_nil,coeff_zero,mul_zero]
  | cons t p ih =>
    rw [eval_cons, coeff_add, term_atZ,mul_add, show eulerTerms k (t::p) =
      (bif Nat.beq k (digit t.2 0) then eulerTerms k p
        else (((k:ℤ) - digit t.2 0)*t.1,t.2) :: eulerTerms k p) from rfl]
    cases he : Nat.beq k (digit t.2 0) with
    | true =>
      rw [Bool.cond_true,ih]
      by_cases hi : i = (digit t.2 0:ℤ)
      · rw [hi, Nat.eq_of_beq_eq_true he,Int.cast_natCast,sub_self,zero_mul,zero_mul,add_zero]
      · rw [coeff_single_of_ne hi,mul_zero,zero_add]
    | false =>
      rw [Bool.cond_false, eval_cons, coeff_add,term_atZ,ih]
      dsimp only
      by_cases hi : i = (digit t.2 0:ℤ)
      · rw [hi,coeff_single_same,coeff_single_same,Int.cast_mul,Int.cast_sub,Int.cast_natCast,
          Int.cast_natCast]
        ring
      · rw [coeff_single_of_ne hi,coeff_single_of_ne hi,mul_zero]

theorem Rep.eulerFactor (h : Rep high (.top R H) y p f) (s : Slopes L R H) (k : ℕ) :
    Rep high (.top R H) y (euler k p) ((k:F⸨X⸩)*f - delta L f) := by
  intro hp
  have ha := h hp
  have hs : Stable (.top R H) L := s
  refine ⟨ha.bound.factor hs _,?_⟩
  have hb := ha.error.factor hs k
  rw [← factor_sub] at hb
  generalize he : val (atZ y) p = g at hb
  have hg := ha.bounded
  rw [he] at hg
  have hc : ∀ i, (val (atZ y) (euler k p)).coeff i = ((k:F)-i)*g.coeff i := by
    intro i
    rw [← he]
    exact euler_coeff y _ _ _
  suffices hd : Bound (.top R H) high.n high.d
      (((k:F⸨X⸩)*g - delta L g) - val (atZ y) (euler k p)) by
    simpa only [sub_add_sub_cancel] using hb.add hd
  have hv (i : ℤ) : (((k:F⸨X⸩)*g - delta L g) - val (atZ y) (euler k p)).coeff i =
      -L (g.coeff i) := by
    rw [coeff_sub,hc,coeff_sub,coeff_nat,coeff_delta]
    ring
  constructor
  · intro i hi
    rw [hv,hg.reg i hi,map_zero,neg_zero]
  · intro i hi
    rw [hv]
    have h₀ := hg.coeff i hi
    rw [sub_zero] at h₀
    exact (s.lower h₀).neg

theorem jet_rep {a : Triple F} {v : Packed}
    (hv : Values high (.top R H) y) (hs : Slopes L R H)
    (h : Rep high (.top R H) y p f) (hV : Rep high (.top R H) y v a.V) (k : ℕ) :
    Rep high (.top R H) y (jets v p k) (a.jet L f k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact hV.mul (ih.eulerFactor hs _) hv

end

end QS.ParticularAlg.Fast.Rows.Code
