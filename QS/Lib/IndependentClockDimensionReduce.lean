module

public import QS.Lib.IndependentClockDimensionFirstOrder
import Mathlib.Tactic.LinearCombination

/-! Specialize the normalized system modulo the common scale. This
quotient has a derivation even when the ordinary residue field does not. -/

public section

namespace QS.IndependentClock.Direction

open ActiveClock

variable {K : Type*} [Field K] {R : Subring K} {D : Derivation ℤ K K}
  {d : Derivation ℤ R R} {r μ : R} {Q : Type*} [CommRing Q]
  {δ : Derivation ℤ Q Q} {π : R →+* Q}

structure Specialize (D : Derivation ℤ K K) (d : Derivation ℤ R R)
    (δ : Derivation ℤ Q Q) (π : R →+* Q) (r μ : R) : Prop where
  nz : r.val ≠ 0
  val : ∀ z, (d z).val = D z.val
  comm : ∀ z, δ (π z) = π (d z)
  dr : D r.val = r.val*μ.val
  zero : π r = 0

namespace Specialize

variable (p : Specialize D d δ π r μ) {t b A L C X E n i : R}

include p

theorem plain (z y : R) (h : D z.val = y.val) : δ (π z) = π y := by
  rw [p.comm]
  exact congrArg π (Subtype.ext ((p.val _).trans h))

theorem norm (z y : R) (h : D (r.val*z.val) = r.val*y.val) :
    δ (π z)+π μ*π z = π y := by
  rw [p.comm,← map_mul,← map_add]
  apply congrArg π
  apply Subtype.ext
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.dr] at h
  simp only [Subring.coe_add,Subring.coe_mul,p.val]
  apply mul_left_cancel₀ p.nz
  linear_combination h

theorem twice (z y : R) (h : 2*D (r.val*z.val) = r.val*y.val) :
    2*(δ (π z)+π μ*π z) = π y := by
  rw [p.comm,← map_mul,← map_add,← map_ofNat π 2,← map_mul]
  apply congrArg π
  apply Subtype.ext
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,p.dr] at h
  simp only [Subring.coe_add,Subring.coe_mul,p.val,
    show (2:R).val = (2:K) from map_ofNat R.subtype 2]
  apply mul_left_cancel₀ p.nz
  linear_combination h

theorem normal (h : First R D t.val b.val r.val A.val L.val C.val X.val E.val n.val i.val) :
    Normal δ (π t) (π b) (π μ) (π A) (π L) (π C) (π X) (π E*π n) (π E*π i) := by
  have hc (m : ℕ) [m.AtLeastTwo] : (OfNat.ofNat m:R).val = (OfNat.ofNat m:K) :=
    map_ofNat R.subtype m
  constructor
  · have he : (b+2*t)^2-2*(1+t^2) = r*C := by
      apply Subtype.ext
      simp only [Subring.coe_add,show ∀ a b : R, (a-b).val = a.val-b.val from fun _ _ => rfl,Subring.coe_one,Subring.coe_mul,
        Subring.coe_pow,hc 2]
      exact h.conic
    exact sub_eq_zero.mp (by simpa only [map_add,map_sub,map_pow,map_mul,map_ofNat,
      map_one,p.zero,zero_mul] using congrArg π he)
  · have hh := p.plain t ((1+t^2)*b) h.dt
    rw [map_mul,map_add,map_one,map_pow] at hh
    exact hh
  · simpa only [map_add,map_mul,map_neg,map_ofNat,p.zero,zero_mul,add_zero] using
      p.plain b ((-2+t*b)*b+r*(L-A*b)) (by simpa [hc 2] using h.db)
  · obtain ⟨u,hu,hu'⟩ := h.da
    have hh := p.twice A (2*(2+t*b)*A+X+(3*t+b)*(E*n)+r*⟨u,hu⟩)
      (by simpa [hc 2,hc 3] using hu')
    simpa only [map_add,map_mul,map_ofNat,p.zero,zero_mul,add_zero] using hh
  · obtain ⟨u,hu,hu'⟩ := h.dl
    have hh := p.twice L (4*t*b*L+b*X+(26-10*t^2-9*t*b-4*b^2)*(E*n)+r*⟨u,hu⟩)
      (by simpa [hc 4,hc 26,hc 10,hc 9] using hu')
    simpa only [map_add,map_mul,map_pow,map_sub,map_ofNat,p.zero,zero_mul,add_zero] using hh
  · have hh := p.norm C (2*t*b*C+2*(b+2*t)*(L-A*b)) (by simpa [hc 2] using h.dc)
    simpa only [map_add,map_mul,map_sub,map_ofNat] using hh
  · obtain ⟨u,hu,hu'⟩ := h.dx
    have hh := p.norm X (t*b*X+2*t*(E*n)+r*⟨u,hu⟩) (by simpa [hc 2] using hu')
    simpa only [map_add,map_mul,map_ofNat,p.zero,zero_mul,add_zero] using hh
  · obtain ⟨u,hu,hu'⟩ := h.dn
    have hh := p.norm (E*n) ((-2+t*b)*(E*n)+r*⟨u,hu⟩) (by simpa [hc 2] using hu')
    simpa only [map_add,map_mul,map_neg,map_ofNat,p.zero,zero_mul,add_zero] using hh
  · have hh := p.norm (E*i) (t*b*(E*i)-r*(A*(E*i))) h.di
    simpa only [map_mul,map_sub,p.zero,zero_mul,sub_zero] using hh
  obtain ⟨u,hu,hu'⟩ := h.eqn
  have hh : row t b A L C X (E*n) (E*i)+r*⟨u,hu⟩ = 0 := by
    apply Subtype.ext
    unfold row at hu' ⊢
    simp only [show ∀ z : R, z.val = R.subtype z from fun _ => rfl,map_add,map_mul,map_sub,
      map_neg,map_pow,map_zero,map_ofNat]
    exact hu'
  unfold row at hh ⊢
  simpa only [map_add,map_mul,map_sub,map_neg,map_pow,map_ofNat,map_zero,p.zero,zero_mul,
    add_zero] using congrArg π hh

end Specialize
end QS.IndependentClock.Direction
