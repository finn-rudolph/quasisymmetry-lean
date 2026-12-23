module

public import QS.Proofs.AlgFastRowsDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The leading equations are incompatible with transcendental R.
Clear a linear denominator three times, even if it vanishes. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open Polynomial

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {R H x A : F} {i : ℤ}

theorem Deg.affine (h : Deg R H i x) (hi : i < 6) :
    ∃ a b c : ℂ, x = algebraMap ℂ F a * R + algebraMap ℂ F b * H + algebraMap ℂ F c := by
  induction h with
  | zero => exact ⟨0,0,0,by simp⟩
  | scalar _ c => exact ⟨0,0,c,by simp⟩
  | add _ _ ih jh =>
    obtain ⟨a,b,c,rfl⟩ := ih hi
    obtain ⟨a',b',c',rfl⟩ := jh hi
    exact ⟨a+a',b+b',c+c',by simp only [map_add]; ring⟩
  | r h _ =>
    obtain ⟨a,rfl⟩ := h.small (by omega)
    exact ⟨a,0,0,by simp [mul_comm]⟩
  | h h _ =>
    obtain ⟨b,rfl⟩ := h.small (by omega)
    exact ⟨0,b,0,by simp [mul_comm]⟩

/-- An affine relation for RH clears a degree-k polynomial with
the kth power of one linear denominator. -/
theorem Deg.clear {b : ℂ} {p : ℂ[X]} (hd : aeval R p = (R + algebraMap ℂ F b)*H)
    (hp : p.natDegree ≤ 2) (h : Deg R H i x) {k : ℕ} (hi : i ≤ 3*(k:ℤ)+2) :
    ∃ q : ℂ[X], q.natDegree ≤ 2*k ∧ aeval R q = (R + algebraMap ℂ F b)^k*x := by
  induction h generalizing k with
  | zero => exact ⟨0, by simp⟩
  | scalar _ c =>
    refine ⟨(X + C b)^k * C c, ?_, by simp⟩
    apply natDegree_mul_le.trans
    have hu := natDegree_pow_le (p := X + C b) (n := k)
    rw [natDegree_X_add_C] at hu
    rw [natDegree_C]
    omega
  | add _ _ ih jh =>
    obtain ⟨u,hu,eu⟩ := ih hi
    obtain ⟨v,hv,ev⟩ := jh hi
    exact ⟨u+v,natDegree_add_le_of_degree_le hu hv,by rw [map_add, eu, ev, mul_add]⟩
  | r h ih =>
    cases k with
    | zero => rw [h.eq_zero (by omega), mul_zero]; exact ⟨0,by simp⟩
    | succ k =>
      obtain ⟨q,hq,eq⟩ := ih (k := k) (by omega)
      refine ⟨q * (X + C b) * X, ?_, by simp only [map_mul, map_add, aeval_C, aeval_X, eq, pow_succ]; ring⟩
      apply natDegree_mul_le.trans
      have hu := natDegree_mul_le (p := q) (q := X + C b)
      rw [natDegree_X_add_C] at hu
      rw [natDegree_X]
      omega
  | h h ih =>
    cases k with
    | zero => rw [h.eq_zero (by omega), mul_zero]; exact ⟨0,by simp⟩
    | succ k =>
      obtain ⟨q,hq,eq⟩ := ih (k := k) (by omega)
      exact ⟨q*p,natDegree_mul_le.trans (by omega),by rw [map_mul, eq, hd, pow_succ]; ring⟩

theorem eliminate (ha : Scalar A) (hn : A ≠ 0)
    (h8 : Deg R H 5 (36*A*R^2 - 12*R*H))
    (h14 : Deg R H 11 (-34*A*R^4 + 14*R^3*H)) : Scalar R := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  obtain ⟨e,rfl⟩ := ha
  obtain ⟨a,b,c,he⟩ := h8.affine (by decide)
  let p : ℂ[X] := C (3*e)*X^2 + C (-(a/12))*X + C (-(c/12))
  have hd : aeval R p = (R + algebraMap ℂ F (b/12))*H := by
    simp only [p,map_add,map_mul,map_pow,aeval_X,aeval_C,map_neg,map_div₀,map_ofNat]
    linear_combination he/12
  have hp : p.natDegree ≤ 2 := by
    unfold p
    compute_degree!
  have hc := (h8.r.r.times_int 7).add (h14.times_int 6)
  have hr : Deg R H 11 (R^4) := by
    have h := hc.scale (48*e)⁻¹
    have ne : 48*algebraMap ℂ F e ≠ 0 := mul_ne_zero (by norm_num) hn
    rw [map_inv₀,map_mul,map_ofNat] at h
    convert h.mono (by decide : (5:ℤ)+3+3 ≤ 11) using 1
    symm
    apply mul_left_cancel₀ ne
    rw [mul_inv_cancel_left₀ ne]
    push_cast
    ring
  obtain ⟨q,hq,hq'⟩ := Deg.clear hd hp hr (k := 3) (by decide)
  apply complex_of_algebraic
  by_contra ht
  have hi := transcendental_iff_injective.mp (show Transcendental ℂ R from ht)
  have heq : q = (X + C (b/12))^3 * X^4 := hi (by simpa using hq')
  rw [heq, natDegree_mul (pow_ne_zero _ (monic_X_add_C _).ne_zero) (pow_ne_zero _ X_ne_zero),
    natDegree_X_pow, natDegree_pow, natDegree_X_add_C] at hq
  omega

end

end QS.ParticularAlg.Fast.Rows
