module

public import QS.Lib.ParticularAlgEqualRow
public import QS.Lib.ParticularAlgConstants
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic obstructions for the two possible rates. These polynomial
eliminations work even when the differential quotient has nilpotents. -/

@[expose] public section

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℂ R] {u y : R}

def elim (a b c d e f g : R) : R :=
  let r := a*e-b*d
  let l := a*(a*f-d*c)-b*r
  let m := a*(a*g)-c*r
  a*m^2-b*m*l+c*l^2

omit [Algebra ℂ R] in
theorem eliminate {a b c d e f g : R}
    (h : a*u^2+b*u+c=0) (k : d*u^3+e*u^2+f*u+g=0) : elim a b c d e f g = 0 := by
  let r := a*e-b*d
  let l := a*(a*f-d*c)-b*r
  let m := a*(a*g)-c*r
  have hh : l*u+m=0 := by
    unfold l m r
    linear_combination a^2*k-(a*d*u+(a*e-b*d))*h
  change a*m^2-b*m*l+c*l^2=0
  rw [show m = -(l*u) from by linear_combination hh]
  linear_combination l^2*h

def obstruction (y : R) :=
  let a := 10*y^2+23*y+4
  let b := 100*y^2-416*y
  let c := -2640*y^2
  let A := (20*y+23)*(2*y*(y+1))
  let B := (200*y-416)*(2*y*(y+1))
  let C := (-5280*y)*(2*y*(y+1))
  elim a b c (-A+2*a*(1-y))
    (A+2*a*(2+12*y)-B+b*(1-y)) (B+b*(2+12*y)-C) C

theorem eliminate_three (δ : Derivation ℂ R R)
    (hu : δ u = u*(u-((u-12)*y-2)))
    (hy : δ y = 2*y*(y+1)*(1-u))
    (h : 10*u^2*y^2+23*u^2*y+4*u^2+100*u*y^2-416*u*y-2640*y^2=0) :
    obstruction y = 0 := by
  have hh := congrArg δ h
  have hm (n : ℕ) [n.AtLeastTwo] : δ (OfNat.ofNat n) = 0 := δ.map_natCast n
  simp only [map_sub,map_add,Derivation.leibniz,pow_two,smul_eq_mul,hm 10,hm 23,hm 4,hm 100,
    hm 416,hm 2640,hy,hu,map_zero] at hh
  unfold obstruction
  apply eliminate (u := u)
  · linear_combination h
  · linear_combination hh

theorem obs_ne : obstruction (X : ℂ[X]) ≠ 0 := by
  intro h
  have hh := congrArg (evalRingHom (1:ℂ)) h
  norm_num [obstruction,elim] at hh

variable {V : ValuationSubring Germ} {k x p T j n i b pp d f H z : Germ}
  {D : Germ → Germ} {q : Collapse (ringAt k x p T j) V D R}

theorem unital (hz : Image q z y) (h : z ∈ alg k)
    (ht : Transcendental ℂ z) (P : ℂ[X]) (hn : P ≠ 0) : aeval y P ≠ 0 := by
  have hp : Image q (aeval z P) (aeval y P) ∧ aeval z P ∈ alg k := by
    clear hn
    induction P using Polynomial.induction_on with
    | C a =>
      rw [aeval_C,aeval_C]
      exact ⟨Image.scalar q _,const_mem _ _⟩
    | add p t hp ht =>
      rw [map_add,map_add]
      exact ⟨hp.1.add ht.1,add_mem hp.2 ht.2⟩
    | monomial n a ih =>
      rw [pow_succ,← mul_assoc,map_mul,map_mul (aeval y),aeval_X,aeval_X]
      exact ⟨ih.1.mul hz,mul_mem ih.2 h⟩
  intro he
  have h₁ := hp.1.small he
  have h₃ := q.bound _ (baseIn (inv_mem hp.2))
  have h₄ := (mul_le_of_le_one_right (show 0 ≤ V.valuation (aeval z P) from zero_le) h₃).trans_lt h₁
  rw [← map_mul,mul_inv_cancel₀ (show aeval z P ≠ 0 from fun hw => ht ⟨P,hn,hw⟩),map_one] at h₄
  exact lt_irrefl _ h₄

theorem ytrans (r : Forced k n x p T i b pp d f H) (hH : H ≠ 0) :
    Transcendental ℂ (Signed.Stretch.Y k p T) := by
  intro ha
  obtain ⟨z,hz⟩ := Fast.complex_of_algebraic ha
  have hy : relative (x-p) (Signed.Stretch.Y k p T) = 0 := by
    rw [← hz,Derivation.map_algebraMap]
  have he : relative (x-p) (Signed.Stretch.Y k p T) =
      -2*Signed.Stretch.Y k p T*(Signed.Stretch.Y k p T+1) := by
    let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
    have hg : relative (x-p) (Tilt.norm p T) = k^2/2 := by
      rw [relative_apply,(r.forced_rates r.rH.fixed.D r.G).DG,
        div_eq_iff (sub_ne_zero.mpr (sub_ne_zero.mp r.hs).symm)]
      ring
    have hk : relative (x-p) k = -k := by
      rw [relative_apply,r.Dk,div_eq_iff (sub_ne_zero.mpr (sub_ne_zero.mp r.hs).symm)]
      ring
    have hn := r.hg
    rw [Signed.Stretch.Y,Derivation.leibniz_div,Origin.d_sq,Derivation.leibniz,hk,hg,
      Signed.Stretch.num,smul_zero,add_zero]
    simp only [smul_eq_mul]
    field_simp
    ring
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hn : Signed.Stretch.Y k p T ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 r.hk.ne_zero) (mul_ne_zero (by norm_num) r.hg)
  rw [he] at hy
  have ht := (mul_eq_zero.mp hy).resolve_left (mul_ne_zero (by norm_num) hn)
  apply hH
  have hg := r.hg
  rw [Signed.Stretch.Y] at ht
  field_simp at ht
  linear_combination ht/4-r.G

end

end QS.ParticularAlg.Equal

namespace QS.ParticularAlg.Equal

open LaurentSeries Joint Speed Tilt EndPoint

noncomputable section

open Polynomial

variable {R : Type} [CommRing R] [Algebra ℂ R]
  {V : ValuationSubring Germ} {k x p T j n i b pp d f H : Germ}
  {D : Germ → Germ} {q : Collapse (ringAt k x p T j) V D R}
  {U G Y W J M : R}

def main (d m y : R) :=
  let s := m*(1+y)
  y*(d*s^3+4*d*s^2*y+4*s^3-11*s^2*y-24*s*y^2+16*y^3)+7*s^3+4*s*y^2-32*y^3

theorem main_ne {a b : ℂ} (ha : a ≠ 0) : main (C b) (C a) X ≠ (0 : ℂ[X]) := by
  intro he
  have h := congrArg (evalRingHom (0:ℂ)) he
  simp [main,ha] at h

theorem ident (δ : Derivation ℂ R R) (hu : δ U = U*(U-W))
    (hy : δ Y = 2*Y*(Y+1)*(1-U)) (hm : δ M = 0) (he : Y*U = M*(1+Y))
    (hi : IsUnit U) (hj : IsUnit Y) : W=2-U := by
  have h := congrArg δ he
  rw [Derivation.leibniz,Derivation.leibniz,map_add,δ.map_one_eq_zero,hu,hy,hm] at h
  simp only [smul_eq_mul] at h
  apply (hi.mul hj).mul_left_cancel
  linear_combination -h + 2*Y*(1-U)*he

theorem constant {A : R} (hm : M ≠ 0)
    (ha : ∃ a : ℂ, algebraMap ℂ R a = A)
    (hb : ∃ b : ℂ, algebraMap ℂ R b = M)
    (he : Y*U=M*(1+Y))
    (ht : ∀ P : ℂ[X], P ≠ 0 → aeval Y P ≠ 0)
    (h : Y*(A*U^3+4*A*U^2+4*U^3-11*U^2-24*U+16)+7*U^3+4*U-32=0) : False := by
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  have hn : b ≠ 0 := fun e => hm (by rw [← eb,e,map_zero])
  apply ht _ (main_ne (b := a) hn)
  simp only [main,map_mul,map_pow,map_add,map_sub,map_one,map_ofNat,aeval_C,aeval_X,ea,eb,← he]
  linear_combination Y^3*h

theorem noThree (δ : Derivation ℂ R R)
    (hu : δ U = U*(U-((U-12)*Y-2)))
    (hy : δ Y = 2*Y*(Y+1)*(1-U))
    (h : reduced δ 3 U Y ((U-12)*Y-2) = 0)
    (hq : IsUnit Y) (ht : ∀ P : ℂ[X], P ≠ 0 → aeval Y P ≠ 0) : False := by
  apply ht _ obs_ne
  have he := eliminate_three δ hu hy (three δ hu hy h hq)
  simpa only [obstruction,elim,map_mul,map_pow,map_add,map_sub,map_neg,map_one,map_ofNat,
    aeval_X] using he

end

end QS.ParticularAlg.Equal
