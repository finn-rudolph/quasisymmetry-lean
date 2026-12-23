module

public import QS.Proofs.TransverseInvPathBase
public import QS.Proofs.TransverseInvLift
public import QS.Proofs.TransverseInvFalling
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose a signed square root of y K at a linear pole. Its derivative follows from the algebraic
equation in the ambient field, without a choice of a square root on a global curve. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField PowerSeries

noncomputable section

theorem positive_root (k : ℝ⟦X⟧) (p : 0 < constantCoeff k) :
    ∃ r : ℝ⟦X⟧, r^2 = k := by
  let a := C (Real.sqrt (constantCoeff k))
  let f := Polynomial.X^2 - Polynomial.C k
  let I : Ideal ℝ⟦X⟧ := Ideal.span {X}
  have m : f.eval a ∈ I := by
    rw [Ideal.mem_span_singleton, X_dvd_iff]
    simp [f,a,Real.sq_sqrt p.le]
  have d : IsUnit (f.derivative.eval a) := by
    rw [isUnit_iff_constantCoeff]
    have h : Real.sqrt (constantCoeff k) ≠ 0 := (Real.sqrt_pos.mpr p).ne'
    simp [f,a,h]
  obtain ⟨r,b,_⟩ := HenselianRing.is_henselian (I := I) f
    (Polynomial.monic_X_pow_sub_C _ (by decide : 2 ≠ 0)) a m (d.map (Ideal.Quotient.mk I))
  exact ⟨r,by simpa [Polynomial.IsRoot,f,sub_eq_zero] using b⟩

variable [CharZero LField] {z : Jet LField} {o : LField → ℚ} {y : ℝ}

theorem Path.root (h : Path z) (y : ℝ) :
    ∃ v : LField, v^2 = algebraMap ℝ LField y * z.K := by
  obtain ⟨w,g,rfl⟩ := h.origin
  obtain ⟨r,hr⟩ := positive_root w.K g.positive
  have k : (toLaurent r)^2 = (complexJet w).K := by rw [← map_pow,hr]; rfl
  have s : ∃ u : LField, u^2 = algebraMap ℝ LField y := by
    rcases le_total 0 y with a|a
    · exact ⟨algebraMap ℝ LField (Real.sqrt y),by rw [← map_pow, Real.sq_sqrt a]⟩
    · refine ⟨algebraMap ℂ LField Complex.I * algebraMap ℝ LField (Real.sqrt (-y)),?_⟩
      rw [mul_pow,← map_pow,← map_pow, Complex.I_sq,Real.sq_sqrt (neg_nonneg.mpr a),
        map_neg,map_neg,map_one]
      ring
  obtain ⟨u,hu⟩ := s
  exact ⟨u*toLaurent r,by rw [mul_pow,hu,k]⟩

structure Oriented (z : Jet LField) (o : LField → ℚ) (y : ℝ) (v : LField) : Prop where
  nz : v ≠ 0
  pole : o v < 0
  root : v^2 = algebraMap ℝ LField y*z.K
  order : 2*o v = o z.K
  leading : Higher o (z.X-v) (o v)
  drift : z.D v = v*(z.p-z.X)

theorem Path.oriented (h : Path z) (ho : Over o) (hk : o z.K < 0) (a : LinearEnd z o y) :
    ∃ v, Oriented z o y v := by
  obtain ⟨v,hv⟩ := h.root y
  have n := left_ne_zero_of_mul_eq_one h.unit
  have b : algebraMap ℝ LField y ≠ 0 := (map_ne_zero _).mpr a.nonzero
  have nv : v ≠ 0 := fun e => mul_ne_zero b n (hv.symm.trans (by rw [e]; norm_num))
  have eq := ho.pow nv 2
  rw [hv,ho.mul _ _ b n,ho.base _ a.nonzero,zero_add,Nat.cast_ofNat] at eq
  have d : z.D v = v*(z.p-z.X) := by
    have r := congrArg z.D hv
    rw [h.der.sq,h.der.mul,h.der.const,h.dK] at r
    norm_num at r
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero nv)
    linear_combination r - 2*(z.p-z.X)*hv
  have shift : Higher o ((z.X-v)*(z.X+v)) (2*o v) := by
    obtain ⟨q,l,t⟩ := a.2.2
    have e := ho.ge_mul t (show OrdGe o z.K (o z.K) from Or.inr le_rfl)
    rw [show (z.r*z.X^2-algebraMap ℝ LField y)*z.K = (z.X-v)*(z.X+v) by
      linear_combination z.X^2*h.unit + hv] at e
    exact ⟨_,by linarith,e⟩
  have pair : Higher o (z.X-v) (o v) ∨ Higher o (z.X+v) (o v) := by
    by_cases l : z.X-v = 0
    · exact Or.inl (by rw [l]; exact Higher.zero _ _)
    by_cases r : z.X+v = 0
    · exact Or.inr (by rw [r]; exact Higher.zero _ _)
    have e := shift.lt (mul_ne_zero l r)
    rw [ho.mul _ _ l r] at e
    rcases lt_or_ge (o v) (o (z.X-v)) with g|g
    · exact Or.inl ⟨_,g,Or.inr le_rfl⟩
    exact Or.inr ⟨o (z.X+v),by linarith,Or.inr le_rfl⟩
  rcases pair with l|r
  · exact ⟨v,nv,by linarith,hv,eq.symm,l,d⟩
  exact ⟨-v,neg_ne_zero.mpr nv,by rw [ho.neg nv]; linarith,by linear_combination hv,
    by rw [ho.neg nv,← eq],by rwa [sub_neg_eq_add,ho.neg nv],
    by rw [h.der.neg,d]; ring⟩

end

end QS.RankTransverse.V
