module

public import QS.Proofs.TransverseCenterSites
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A single recurrence for the three line specializations at the
star. The spin error differs from zero by (1-θ²)Y² on a line. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

def errLine (w : Chart A) (d : A) := 4*(w.b-2)-d*w.y
def errSpin (w : Chart A) (d : A) := w.errS-(1-d^2)*w.y^2

namespace Trace

variable (p : Trace w D χ K)

theorem product {n : ℕ} (a z : A) (h : ∀ i < n, p.coeff i z = 0) :
    p.coeff n (a*z) = algebraMap ℂ K (χ a)*p.coeff n z := by
  rw [coeff,map_mul,PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))]
  · rw [p.value]; rfl
  intro k hk he
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  have hlt : k.2 < n := by
    by_contra! h
    exact he (Prod.ext (by omega) (by omega))
  rw [show PowerSeries.coeff k.2 (p.φ z) = 0 from h _ hlt,mul_zero]

theorem coupled {e b a r s t : A} (hz : χ s = 0)
    (he : p.φ (D e) = p.φ (r*e+s*b)) (hb : p.φ (D b) = p.φ (a*b+t*e))
    (te : Check χ p r e) (tb : Check χ p a b) :
    p.φ b = 0 := by
  have all (n) : p.coeff n e = 0 ∧ p.coeff n b = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have h := p.deriv e n
      rw [he,map_add,map_add] at h
      change p.coeff n (r*e)+p.coeff n (s*b) = n*p.coeff n e at h
      rw [p.product _ e (fun i hi => (ih i hi).1),p.product _ b (fun i hi => (ih i hi).2),
        hz,map_zero,zero_mul,add_zero] at h
      have h₀ : p.coeff n e = 0 := by
        by_contra hn
        apply hn
        apply te
        apply (algebraMap ℂ K).injective
        rw [map_natCast]
        exact mul_right_cancel₀ hn h
      refine ⟨h₀,?_⟩
      have j := p.deriv b n
      rw [hb,map_add,map_add] at j
      change p.coeff n (a*b) + p.coeff n (t*e) = n*p.coeff n b at j
      rw [p.product _ b (fun i hi => (ih i hi).2),
        p.product _ e (fun i hi => (ih i hi).1),h₀,mul_zero,add_zero] at j
      by_contra hn
      apply hn
      apply tb
      apply (algebraMap ℂ K).injective
      rw [map_natCast]
      exact mul_right_cancel₀ hn j
  ext n; rw [map_zero]; exact (all n).2

theorem line_error (g : w.Star χ) (f : w.Rules D) (hx : p.φ w.x = 0)
    (ht : p.φ (w.t-1) = 0) (ha : p.φ w.errA = 0)
    (θ : ℂ) (choice : θ = 1 ∨ θ = 0 ∨ θ = -1)
    (hb : p.coeff 2 (w.errLine (algebraMap ℂ A θ)) = 0)
    (hs : p.coeff 4 (w.errSpin (algebraMap ℂ A θ)) = 0) :
    p.φ (w.errLine (algebraMap ℂ A θ)) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  let j := algebraMap ℂ A (4:ℂ)⁻¹
  let d := algebraMap ℂ A θ
  let r := w.b + j*(2+d)*w.y
  let s := 2*j*(1-d^2)*w.y^2
  have inv : 4*j = 1 := by
    rw [show (4:A) = algebraMap ℂ A 4 by rw [map_ofNat]]
    unfold j
    rw [← map_mul,mul_inv_cancel₀ (by norm_num),map_one]
  have hi := congrArg p.φ inv
  rw [map_mul,map_one,map_ofNat] at hi
  have hj : d*(1-d^2) = 0 := by rcases choice with rfl|rfl|rfl <;> simp [d] <;> ring
  have hθ := congrArg p.φ hj
  rw [map_mul,map_sub,map_one,map_pow,map_zero] at hθ
  have eq := p.axis hx f.core.2
  rw [map_mul,map_ofNat,map_sub,map_add,map_mul,map_mul,ha,mul_zero,add_zero] at eq
  have he := sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by norm_num))
  rw [errA,map_add,map_mul,map_ofNat] at ha
  rw [map_sub,map_one,sub_eq_zero] at ht
  refine p.coupled (e := w.errSpin d) (a := r) (r := w.speedS) (s := s) (t := j)
    (by simp [s,g.y]) ?_ ?_ ?_ ?_
  · rw [errSpin,map_sub,D.leibniz,show D (1-d^2) = 0 by
      rw [map_sub,D.map_one_eq_zero,pow_two,D.leibniz,show D d = 0 from D.map_algebraMap _]
      simp,smul_zero,add_zero,smul_eq_mul,pow_two w.y,D.leibniz,smul_eq_mul,f.dy,
      map_sub,he]
    simp only [s,errLine,speedS,map_add,map_mul,map_sub,map_pow,map_ofNat,map_one,hx,ht]
    apply mul_left_cancel₀ (by norm_num : (2:PowerSeries K) ≠ 0)
    linear_combination 2*p.φ w.y^2*(1-p.φ d^2)*ha -
      p.φ w.y^2*(1-p.φ d^2)*(4*(p.φ w.b-2)-p.φ d*p.φ w.y)*hi +
      p.φ w.y^3*hθ
  · simp only [errLine,map_sub,D.leibniz,smul_eq_mul,show D 4 = 0 from D.map_natCast 4,
      show D 2 = 0 from D.map_natCast 2,D.map_algebraMap,
      f.db,f.dy,add_zero,mul_zero,sub_zero]
    simp only [r,errSpin,errS,map_add,map_sub,map_mul,map_pow,map_ofNat,map_one,hx,ht]
    apply mul_left_cancel₀ (by norm_num : (4:PowerSeries K) ≠ 0)
    linear_combination (2*p.φ d*p.φ w.y-4*p.φ w.b)*ha -
      ((2+p.φ d)*p.φ w.y*(4*(p.φ w.b-2)-p.φ d*p.φ w.y)+
        (16*p.φ w.s-((4*p.φ w.y-32)*p.φ w.b-(p.φ w.y^2+16*p.φ w.y)))-
        (1-p.φ d^2)*p.φ w.y^2)*hi
  · intro n hn
    have e : χ w.speedS = ((4:ℕ):ℂ) := by norm_num [speedS,map_ofNat,g.b,g.t,g.y]
    rwa [← Nat.cast_injective (e.symm.trans hn)]
  intro n hn
  have e : χ r = ((2:ℕ):ℂ) := by simp [r,g.b,g.y]
  rwa [← Nat.cast_injective (e.symm.trans hn)]

end Trace
end
end QS.RankTransverse.V.Fast.Angle.Chart
