module

public import QS.Proofs.PlaceMixtureSubstFit
import QS.Lib.RowLiftSound
import Mathlib.Algebra.Polynomial.Roots

/-! Extract any coefficient of the sinusoid parameter. The two
excluded fibers are dealt with by multiplying by the guard polynomial,
which is nonzero already at zero. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull.Branch

open Cert

noncomputable section

def only (n : ℕ) (p : CPoly) := p.all (fun e => decide (e.2 < 256^n))

theorem change {u v : ℕ → ℂ} {n : ℕ} {p : CPoly}
    (hu : only n p = true) (h : ∀ i < n, u i = v i) : eval u p = eval v p := by
  induction p with
  | nil => rfl
  | cons e p ih =>
    simp only [only,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hu
    rw [eval_cons,eval_cons,ih hu.2,RowLift.mono_eq_prod_lt _ hu.1,RowLift.mono_eq_prod_lt _ hu.1]
    congr 2
    exact Finset.prod_congr rfl fun i hi => by rw [h _ (Finset.mem_range.mp hi)]

def strip (j : ℕ) (m : ℕ) := m - digit m j * 256^j

def part (j d : ℕ) : CPoly → CPoly
  | [] => []
  | e::p => if digit e.2 j = d then (e.1,strip j e.2) :: part j d p else part j d p

def uni (u : ℕ → ℂ) : CPoly → Polynomial ℂ
  | [] => 0
  | e::p => Polynomial.monomial (digit e.2 3) (e.1 * mono u (strip 3 e.2)) + uni u p

theorem read (u : ℕ → ℂ) (p : CPoly) (d : ℕ) :
    (uni u p).coeff d = eval u (part 3 d p) := by
  induction p with
  | nil => simp [uni,part]
  | cons e p ih =>
    by_cases h : digit e.2 3 = d
    · simp [part,uni,h,ih]
    simp [part,uni,Polynomial.coeff_monomial,h,ih]

theorem scale (u v : ℕ → ℂ) (t : ℂ) (h : ∀ i, v i = u i * if i = 3 then t else 1)
    (hu : u 3 = 1) (m : ℕ) : mono v m = mono u (strip 3 m) * t ^ digit m 3 := by
  have hh := (RowLiftAlt.mono_sub_units u (j := 3) _ m le_rfl).1
  rw [hu,one_pow,mul_one] at hh
  rw [strip,← hh,mono_eq_prod _ (show m ≤ m+4 by omega),mono_eq_prod _ (show m ≤ m+4 by omega)]
  simp_rw [h,mul_pow,ite_pow,one_pow]
  rw [Finset.prod_mul_distrib]
  simp

variable {b : Branch} {e : ℕ → ℂ} {V M a g : ℂ} {p : CPoly}

theorem specialize (b : Branch) (e : ℕ → ℂ) (V M t : ℂ) (p : CPoly) :
    (uni (b.base e V M 1) p).eval t = eval (b.base e V M t) p := by
  have hs : ∀ i, b.base e V M t i = b.base e V M 1 i * if i = 3 then t else 1 := by
    intro i
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | i+6 => simp [base]
  induction p with
  | nil => simp [uni]
  | cons e p ih =>
    rw [uni,Polynomial.eval_add,Polynomial.eval_monomial,ih,eval_cons,scale _ _ t hs rfl,mul_assoc]

theorem all_zero {q : Polynomial ℂ} (hv : V ≠ 0) (hm : M ≠ 0)
    (h : ∀ t : ℂ, t*(t-V)-V*M ≠ 0 → t*(1-t)+M ≠ 0 → q.eval t = 0) : q = 0 := by
  let X := Polynomial.X (R := ℂ)
  let guard := (X*(X-Polynomial.C V)-Polynomial.C (V*M)) * (X*(1-X)+Polynomial.C M)
  have hn : guard ≠ 0 := by
    intro hg
    have := congrArg (Polynomial.eval (0:ℂ)) hg
    simp [guard,X,hv,hm] at this
  have he : guard*q = 0 := by
    apply Polynomial.funext
    intro t
    simp only [Polynomial.eval_mul,Polynomial.eval_zero]
    by_cases hd : t*(t-V)-V*M = 0
    · simp [guard,X,hd]
    by_cases hz : t*(1-t)+M = 0
    · simp [guard,X,hz]
    rw [h t hd hz,mul_zero]
  exact (mul_eq_zero.mp he).resolve_left hn

def valid (b : Branch) (p : CPoly) := b.good p && only 6 (b.normalized p)

theorem coeff_zero (hp : Parameters e b.R g a V M) (h : b.tail e g a V)
    (hc : b.valid p = true) (he : sample e b.R V a M p) (d : ℕ) :
    eval (b.base e V M 1) (part 3 d (b.normalized p)) = 0 := by
  rw [← read]
  suffices hh : uni (b.base e V M 1) (b.normalized p) = 0 by rw [hh,Polynomial.coeff_zero]
  rw [valid,Bool.and_eq_true] at hc
  apply all_zero hp.nv hp.nm
  intro t hd hz
  obtain ⟨k,z,hk,hD,hz',hh⟩ := he t hd
  have hn : z ≠ 0 := by intro h'; apply hz; rw [← hz',h']; simp
  rw [specialize]
  refine Eq.trans (change hc.2 ?_) (normalized_zero hp h hc.1 hk hD hz' hn hh)
  intro i hi
  interval_cases i <;> rfl

end
end QS.PressurePlace.LiftJet.Spin.Pull.Branch
