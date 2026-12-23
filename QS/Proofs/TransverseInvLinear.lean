module

public import QS.Proofs.TransverseInvCompact
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The linear end with a distinguished real parameter. The degree-four coefficient after clearing
the Riccati equation kills the remaining intercept in the logarithmic speed. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

theorem transc {D : F → F} (h : IsRealDeriv D) {u : F} (hu : D u ≠ 0) :
    Transcendental ℝ u :=
  Transcendental.of_tower_top ℝ (L := constants h)
    (h.transcendental_of_deriv_ne_zero (fun _ he => he) hu)

theorem coefficient4 {x : F} (hx : Transcendental ℝ x) (a b c d e f : ℝ)
    (he : algebraMap ℝ F a*x^5 + algebraMap ℝ F b*x^4 + algebraMap ℝ F c*x^3 +
      algebraMap ℝ F d*x^2 + algebraMap ℝ F e*x + algebraMap ℝ F f = 0) : b = 0 := by
  let p : ℝ[X] := C a * X^5 + C b * X^4 + C c * X^3 + C d * X^2 + C e * X + C f
  have hp : p = 0 := by
    apply (transcendental_iff_injective.mp hx)
    simp only [p,map_add,map_mul,map_pow,aeval_C,aeval_X,map_zero]
    exact he
  have q := congrArg (fun u : ℝ[X] => u.coeff 4) hp
  simpa [p,coeff_C_mul,coeff_X_pow] using q

theorem odd_intercept {H Z Z' y c e t g a b i : F}
    (h1 : H = Z^2+c) (h2 : Z*Z' = (H+g)*Z+i)
    (h3 : (H*(H+e)-2*e*Z^2)*Z' =
      ((H+e)*Z)^2 + 2*y*(H*t+a*Z+b)-y^2) :
    (c+g-3*e)*Z^5 + i*Z^4 + ((2*c-e)*(c+g)+c*(c+e)-(c+e)^2-2*y*t)*Z^3 +
      (i*(2*c-e)-2*y*a)*Z^2 + (c*(c+e)*(c+g)-2*y*(c*t+b)+y^2)*Z + i*c*(c+e) = 0 := by
  subst H
  linear_combination Z*h3 - ((Z^2+c)*(Z^2+c+e)-2*e*Z^2)*h2

theorem odd_intercept_real {H Z Z' : F} (hx : Transcendental ℝ Z) (y c e t g a b i : ℝ)
    (hc : H = Z^2 + algebraMap ℝ F c)
    (hi : Z*Z' = (H+algebraMap ℝ F g)*Z + algebraMap ℝ F i)
    (hd : (H*(H+algebraMap ℝ F e)-2*algebraMap ℝ F e*Z^2)*Z' =
      ((H+algebraMap ℝ F e)*Z)^2 + 2*algebraMap ℝ F y*
      (H*algebraMap ℝ F t+algebraMap ℝ F a*Z+algebraMap ℝ F b)-(algebraMap ℝ F y)^2) :
    i = 0 := by
  apply coefficient4 hx (c+g-3*e) i ((2*c-e)*(c+g)+c*(c+e)-(c+e)^2-2*y*t)
    (i*(2*c-e)-2*y*a) (c*(c+e)*(c+g)-2*y*(c*t+b)+y^2) (i*c*(c+e))
  simp only [map_add,map_mul,map_sub,map_pow,map_ofNat]
  exact odd_intercept hc hi hd

theorem linear_speed {K DK Z : F} (y c g : ℝ) (hy : y ≠ 0)
    (hc : algebraMap ℝ F y * K = Z^2 + algebraMap ℝ F c)
    (hd : algebraMap ℝ F y * DK = 2*(algebraMap ℝ F y*K + algebraMap ℝ F g)*Z) :
    Repeated K DK := by
  have hy' := (map_ne_zero (algebraMap ℝ F)).mpr hy
  refine ⟨-g/y,4*y,-4*c,?_⟩
  simp only [map_div₀,map_mul,map_neg,map_ofNat]
  apply mul_left_cancel₀ (pow_ne_zero 2 hy')
  rw [← mul_pow,hd,mul_pow,show Z^2 = algebraMap ℝ F y*K-algebraMap ℝ F c from
    eq_sub_of_add_eq hc.symm]
  field_simp
  ring

variable [CharZero LField] {z : Jet LField} {Z : LField} {y t e g a : ℝ}

theorem Principal.repeated (p : Principal z Z y t e g a) (h : Moving z) :
    Repeated z.K (z.D z.K) := by
  obtain ⟨c,f,i,b,hc,hf,hi,hb⟩ := p.global h
  rw [p.intercept h c f hc hf, map_zero, add_zero] at hf
  let m := algebraMap ℝ LField
  let H := m y*z.K
  have hd : z.D H = m y*z.D z.K := by
    dsimp [H,m]; rw [h.der.mul,h.der.const,zero_mul,zero_add]
  have hz : z.D H = 2*Z*z.D Z := by
    rw [show H = Z^2 + algebraMap ℝ LField c from hc,h.der.add,h.der.sq,h.der.const,add_zero]
  have hm : z.D Z ≠ 0 := by
    intro h0
    rw [hd,h0,mul_zero] at hz
    exact mul_ne_zero ((_root_.map_ne_zero m).mpr p.y0) h.changeK hz
  have hz' : Z*z.D Z = H*(z.p-z.X) := by
    have q := hd.symm.trans hz
    rw [h.dK] at q
    dsimp [H]
    linear_combination (-1/2)*q
  have hy : H*z.r = m y := by dsimp [H]; rw [mul_assoc,h.unit,mul_one]
  have hdiff : z.D H*z.X + H*z.D z.X =
      z.D H*Z + (H+m e)*z.D Z := by
    have q := congrArg z.D hf
    rw [h.der.mul,h.der.mul _ Z,h.der.add,h.der.const,add_zero] at q
    exact q
  rw [hz] at hdiff
  have eq : (H*(H+m e)-2*m e*Z^2)*z.D Z =
      ((H+m e)*Z)^2 + 2*m y*(H*m t + m a*Z + m b)-(m y)^2 := by
    calc
      _ = H^2*z.D z.X := by
        change H*z.X = (H+m e)*Z at hf
        linear_combination -H*hdiff + (2*Z*z.D Z)*hf
      _ = (H*z.X)^2 + 2*(H*z.r)*(H*z.T)-(H*z.r)^2 := by rw [h.dX]; ring
      _ = _ := by
        have he : H*z.T = H*m t + m a*Z + m b := by
          change H*(z.T-m t) = m a*Z+m b at hb
          linear_combination hb
        rw [hy,he,hf]
  have h0 := odd_intercept_real (transc h.der hm) y c e t g a b i hc (hz'.trans hi) eq
  rw [h0,map_zero,add_zero] at hi
  apply linear_speed y c g p.y0 hc
  rw [← hd,hz,mul_assoc,hz',hi,mul_assoc]

end

end QS.RankTransverse.V
