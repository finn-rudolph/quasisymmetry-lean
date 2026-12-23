module

public import QS.Proofs.TransverseInvResidues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The five specialized equations cannot hold near E = 0 in a valuation ring. The calculations
here use no differentiation. -/

@[expose] public section

namespace QS.RankTransverse.V

open IsLocalRing

noncomputable section

variable {R S : Type*} [CommRing R] [CommRing S] {d : Params R} {E A B : R}

structure Equations (d : Params R) (E A B : R) : Prop where
  c : poleC d E A B = 0
  m : poleM d E A B = 0
  cd : poleCd d E A B = 0
  md : poleMd d E A B = 0
  n : poleN d E A B = 0

theorem Equations.restrict (f : R →+* S) (hi : Function.Injective f)
    (h : Equations (d.map f) (f E) (f A) (f B)) : Equations d E A B where
  c := hi (by rw [map_poleC, h.c, map_zero])
  m := hi (by rw [map_poleM, h.m, map_zero])
  cd := hi (by rw [map_poleCd, h.cd, map_zero])
  md := hi (by rw [map_poleMd, h.md, map_zero])
  n := hi (by rw [map_poleN, h.n, map_zero])

theorem Equations.map (f : R →+* S) (h : Equations d E A B) :
    Equations (d.map f) (f E) (f A) (f B) where
  c := by rw [← map_poleC, h.c, map_zero]
  m := by rw [← map_poleM, h.m, map_zero]
  cd := by rw [← map_poleCd, h.cd, map_zero]
  md := by rw [← map_poleMd, h.md, map_zero]
  n := by rw [← map_poleN, h.n, map_zero]

variable [IsDomain R]

/-- If a unit times u is divisible by v, so is u. -/
theorem div_unit {u v a b : R} (ha : IsUnit a) (he : u * a + v * b = 0) :
    ∃ w : R, u = v * w := by
  obtain ⟨x,hx⟩ := ha.exists_right_inv
  exact ⟨-(b*x),by linear_combination x * he - u * hx⟩

theorem cramer {u v w a b c f g l : R} (hd : IsUnit (a*g - b*f))
    (h : a*u + b*v + w*c = 0) (h' : f*u + g*v + w*l = 0) :
    ∃ x y : R, u = w*x ∧ v = w*y := by
  obtain ⟨x,hx⟩ := div_unit (u := u) (v := w) (b := g*c - b*l) hd
    (by linear_combination g*h - b*h')
  obtain ⟨y,hy⟩ := div_unit (u := v) (v := w) (b := a*l - f*c) hd
    (by linear_combination a*h' - f*h)
  exact ⟨x,y,hx,hy⟩

theorem cancel_square {u v e x y a b c : R} (he : e ≠ 0)
    (hx : u = e^2 * x) (hy : v = e^2 * y) (h : a*u + b*v + e^2*c = 0) :
    a*x + b*y + c = 0 := by
  rw [hx,hy] at h
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  linear_combination h

variable {k : Type*} [Field k] [CharZero k]
variable (φ : R →+* k) (hl : ∀ a, φ a ≠ 0 → IsUnit a)

include hl in
theorem Equations.no_origin (h : Equations d E A B)
    (he : E ≠ 0) (he0 : φ E = 0) (hr : φ d.r ≠ 0)
    (ha : φ A = 0) (hb : φ B = 0) [ValuationRing R] : False := by
  obtain ⟨s,x,y,hx,hy,hs,hxy⟩ : ∃ s x y : R,
      s*x = A ∧ s*y = B ∧ φ s = 0 ∧ (x = 1 ∨ y = 1) := by
    obtain ⟨t,ht|ht⟩ := ValuationRing.cond A B
    · exact ⟨A,1,t,mul_one A,ht,ha,Or.inl rfl⟩
    · exact ⟨B,t,1,ht,mul_one B,hb,Or.inr rfl⟩
  have hh : IsUnit (cSlope d E A B) := by
    apply hl
    rw [map_cSlope, he0, ha, hb, cSlope_zero]
    exact mul_ne_zero (by norm_num) hr
  have ce := cSlope_eq d E x y s
  rw [hx, hy, h.c] at ce
  obtain ⟨Z,hZ⟩ := div_unit hh ce.symm
  have hs0 : s ≠ 0 := fun hz => he (by rw [hZ, hz]; ring)
  have hc := originC_eq d Z x y s
  have hm := originM_eq d Z x y s
  have hc' := originCd_eq d Z x y s
  rw [← hZ, hx, hy, h.c] at hc
  rw [← hZ, hx, hy, h.m] at hm
  rw [← hZ, hx, hy, h.cd] at hc'
  have c := congrArg φ ((mul_eq_zero.mp hc.symm).resolve_left (pow_ne_zero _ hs0))
  have m := congrArg φ ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ hs0))
  have cd := congrArg φ ((mul_eq_zero.mp hc'.symm).resolve_left (pow_ne_zero _ hs0))
  rw [map_originC, hs, map_zero] at c
  rw [map_originM, hs, map_zero] at m
  rw [map_originCd, hs, map_zero] at cd
  obtain ⟨h1,h2⟩ := origin_residue c m cd
  rcases hxy with rfl | rfl
  · exact one_ne_zero ((map_one φ).symm.trans h1)
  · exact one_ne_zero ((map_one φ).symm.trans h2)

include hl in
theorem Equations.no_isotropic (h : Equations d E A B)
    (he : E ≠ 0) (he0 : φ E = 0) (hk : φ d.K ≠ 0)
    (ha : φ A ^ 2 + 1 = 0) (hb : φ B = φ A) : False := by
  have det : IsUnit (alphaC d E A B * betaM d E A B - betaC d E A B * alphaM d E A B) := by
    apply hl
    rw [map_sub, map_mul, map_mul, map_alphaC, map_betaC, map_alphaM, map_betaM,
      he0, hb, alphaC_at _ _ ha, betaC_at _ _ ha, alphaM_at _ _ ha, betaM_at _ _ ha]
    have h0 : φ A ≠ 0 := by intro e; rw [e] at ha; norm_num at ha
    rw [show (288 : k) * (2664 * φ A) - 144 * φ A * 432 = 705024 * φ A by ring]
    exact mul_ne_zero (by norm_num) h0
  have c := (isoC d E A B).symm.trans h.c
  have m := (isoM d E A B).symm.trans h.m
  have cd := (isoCd d E A B).symm.trans h.cd
  have md := (isoMd d E A B).symm.trans h.md
  have n := (isoN d E A B).symm.trans h.n
  obtain ⟨u,v,hu,hv⟩ := cramer det c m
  have c' := congrArg φ (cancel_square he hu hv c)
  have m' := congrArg φ (cancel_square he hu hv m)
  have cd' := congrArg φ (cancel_square he hu hv cd)
  have md' := congrArg φ (cancel_square he hu hv md)
  have n' := congrArg φ (cancel_square he hu hv n)
  simp only [map_add, map_mul, map_zero, map_alphaC, map_betaC, map_gammaC,
    map_alphaM, map_betaM, map_gammaM, map_alphaCd, map_betaCd, map_gammaCd,
    map_alphaMd, map_betaMd, map_gammaMd, map_alphaN, map_betaN, map_gammaN,
    he0, hb] at c' m' cd' md' n'
  exact hk (iso_residue ha (φ u) (φ v) c' m' cd' md' n')

include hl in
theorem Equations.impossible (h : Equations d E A B)
    (he : E ≠ 0) (he0 : φ E = 0) (hkr : d.K*d.r = 1) [ValuationRing R] : False := by
  have q := h.map φ
  rw [he0] at q
  have hunit : φ d.K * φ d.r = 1 := by rw [← map_mul, hkr, map_one]
  rcases finite_residue q.c q.m q.cd q.n with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact h.no_origin φ hl he he0 (right_ne_zero_of_mul_eq_one hunit) ha hb
  · exact h.no_isotropic φ hl he he0 (left_ne_zero_of_mul_eq_one hunit) ha hb

end

end QS.RankTransverse.V
