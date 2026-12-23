module

public import QS.Proofs.MixedArcResidue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The logarithmic derivative has a rational leading coefficient whenever the induced residue derivation is zero. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

open QS.MomentField QS.MomentField.Puiseux

variable {p : Germ K} {w a : K} {r q : ℚ}

structure Euler (p : Germ K) (w : K) : Prop where
  mw : w ∈ p.F
  hw : p.v.Exact w 1
  dw : p.D w = 2*w
  quiet : ∀ x, p.Reg x → p.Van (p.D x)

theorem logpow {D : K → K} (hd : IsRealDeriv D) (ha : a ≠ 0) (n : ℕ) :
    D (a^n) = n*(D a/a)*a^n := by
  rcases n with _ | n
  · simp [hd.one]
  · rw [hd.pow,pow_succ]
    push_cast
    field_simp

namespace Euler

variable (h : Euler p w)

include h

theorem power (n : ℤ) : p.D (w^n) = 2*n*w^n := by
  have hn := h.hw.ne
  obtain ⟨k,rfl|rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast,logpow p.hd hn,h.dw]
    push_cast
    field_simp
  · rw [zpow_neg,zpow_natCast,p.hd.inv (pow_ne_zero _ hn),logpow p.hd hn,h.dw]
    push_cast
    field_simp

theorem slope (ha : p.v.Exact a r) (ma : a ∈ p.F) :
    p.Van (p.D a/a-2*(r:K)) := by
  have hn : (r.den : K) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hq : (r.den : ℚ)*r = r.num := by
    have hn' : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    have eq : (r:ℚ) = (r.num:ℚ)/r.den := by
      exact (Rat.num_div_den r).symm
    exact (mul_comm _ _).trans ((eq_div_iff hn').mp eq)
  have hz : p.v.Exact (a^r.den*w^(-r.num)) 0 := by
    refine ⟨mul_ne_zero (pow_ne_zero _ ha.ne) (zpow_ne_zero _ h.hw.ne),?_⟩
    rw [p.v.ho.mul _ _ (pow_ne_zero _ ha.ne) (zpow_ne_zero _ h.hw.ne),
      p.v.ho.pow ha.ne,ord_zpow p.v.ho h.hw.ne,ha.ord_eq,h.hw.ord_eq,hq]
    push_cast
    ring
  have hv := h.quiet _ ⟨mul_mem (pow_mem ma _) (zpow_mem h.mw _),hz.bound⟩
  rw [p.hd.mul,h.power,logpow p.hd ha.ne] at hv
  have hm : p.v.Exact ((r.den:K)*(a^r.den*w^(-r.num))) 0 := by
    have hh : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
    simpa only [map_natCast,zero_add] using (p.v.real_ne hh).mul hz
  apply Germ.prod_eq _ hm (sub_mem (div_mem (p.closed _ ma) ma) (mul_mem (ofNat_mem _ 2) (p.rat r).mem))
  convert hv using 1
  rw [Rat.cast_def]
  push_cast
  field_simp <;> ring

theorem value (ha : p.v.Exact a r) (ma : a ∈ p.F) :
    p.Err r (p.D a-2*(r:K)*a) := by
  have h1 := (h.slope ha ma).mul (Germ.Term.mk ma ha.bound)
  rwa [zero_add,sub_mul,div_mul_cancel₀ _ ha.ne] at h1

end Euler

end
end QS.RankMixed.MixedArc
