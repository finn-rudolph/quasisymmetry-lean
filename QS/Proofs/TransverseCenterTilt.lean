module

public import QS.Proofs.TransverseCenterHOne
public import QS.Proofs.AlgFastBranchMSpecial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The three deviations from H1 and their resonant coefficients.
The scalar laws are those of AlgFastBranchTilt, applied to the
eight-coordinate chart. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

def tiltA (w : Chart A) := (4+w.x)*w.a+w.x
def tiltB (w : Chart A) := w.b-(2+w.a)
def tiltS (w : Chart A) := w.s+2*w.b-2*w.a*(1-w.a)
def tiltP (w : Chart A) := QS.ParticularAlg.Fast.Branch.Signed.mTilt w.x w.a w.b w.s

namespace Trace

variable (p : Trace w D χ K)
  (f : w.Rules D) (g : w.Star χ) (ht : p.φ w.t = 1) (hy : p.φ w.y = 0)

structure TiltLaws : Prop where
  a : 2*p.φ (D w.tiltA) = p.φ ((-4*w.a+3*w.x+8)*w.tiltA +
    2*(2*w.a*w.x+4*w.a+w.x)*w.tiltB)
  s : 2*p.φ (D w.tiltS) = p.φ ((-12*w.a+4*w.b-5*w.x)*w.tiltS +
    (2*w.a-5*w.x)*w.tiltA+(-12*w.a*w.x+4*w.a-5*w.x^2+w.x)*w.tiltB)
  b : 2*p.φ (D w.tiltB) = p.φ (2*(w.b-w.a)*w.tiltB-w.tiltA+2*w.tiltS)

include f ht hy in
theorem tilt_laws : p.TiltLaws := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  obtain ⟨d,⟨i,j,a⟩,⟨k,l,s⟩⟩ := f.q
  have ha := congrArg p.φ a
  have hs := congrArg p.φ s
  simp only [QS.ParticularAlg.Fast.Branch.Signed.qForm,QS.ParticularAlg.Fast.Branch.Signed.sForm,
    map_mul,map_add,map_sub,map_pow,map_one,map_ofNat,ht,hy,p.c,p.l] at ha hs
  have hx := p.dx f
  simp only [map_sub,map_mul,rate,ht] at hx
  constructor
  · simp only [tiltA,tiltB,map_add,D.leibniz,smul_eq_mul,show D 4 = 0 from D.map_natCast 4,
      map_zero,map_neg,map_mul,map_sub,map_ofNat,hx]
    apply mul_left_cancel₀ (by norm_num : (4:PowerSeries K) ≠ 0)
    linear_combination (4+p.φ w.x)*ha
  · simp only [tiltA,tiltB,tiltS,map_add,map_sub,D.leibniz,smul_eq_mul,
      show D 2 = 0 from D.map_natCast 2,D.map_one_eq_zero,map_zero,map_neg,map_mul,map_pow,
      map_ofNat,map_one,f.db,ht]
    apply mul_left_cancel₀ (by norm_num : (12:PowerSeries K) ≠ 0)
    linear_combination hs + (12*p.φ w.a-6*p.φ w.b-18)*ha
  simp only [tiltA,tiltB,tiltS,map_add,map_sub,show D 2 = 0 from D.map_natCast 2,f.db,
    map_zero,map_mul,map_ofNat,map_one,ht]
  apply mul_left_cancel₀ (by norm_num : (4:PowerSeries K) ≠ 0)
  linear_combination -ha

structure Initially (n : ℕ) : Prop where
  a : ∀ i < n, p.coeff i w.tiltA = 0
  b : ∀ i < n, p.coeff i w.tiltB = 0
  s : ∀ i < n, p.coeff i w.tiltS = 0

theorem twice {z v : A} (e : 2*p.φ (D z) = p.φ v) (n : ℕ) :
    2*((n:K)*p.coeff n z) = p.coeff n v := by
  rw [show (n:K)*p.coeff n z = p.coeff n (D z) from (p.deriv _ _).symm,← p.scale 2]
  unfold coeff
  rw [map_mul,map_ofNat,e]

include g in
theorem tilt_leading {n : ℕ} (u : p.TiltLaws) (l : p.Initially n) :
    ((n:K)-4)*p.coeff n w.tiltA = 0 ∧ ((n:K)-4)*p.coeff n w.tiltS = 0 ∧
    2*((n:K)-2)*p.coeff n w.tiltB = -p.coeff n w.tiltA+2*p.coeff n w.tiltS := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a := p.twice u.a n
  have s := p.twice u.s n
  have b := p.twice u.b n
  rw [p.add,p.product _ _ l.a,p.product _ _ l.b] at a
  rw [p.add,p.add,p.product _ _ l.s,p.product _ _ l.a,p.product _ _ l.b] at s
  rw [p.add,p.sub,p.product _ _ l.b,p.scale] at b
  simp only [map_add,map_sub,map_mul,map_neg,map_ofNat,map_pow,g.a,g.b,g.x,map_zero] at a b s
  exact ⟨by linear_combination a/2,by linear_combination s/2,by linear_combination b⟩

include f g in
theorem tilt_low_x : ∀ i < 2, p.coeff i w.x = 0 :=
  p.below (p.dx f) (by norm_num [rate,map_ofNat,g.x,g.b,g.a,g.t])

include f g in
theorem tilt_low_a (l : p.Initially 2) : ∀ i < 2, p.coeff i w.a = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro i hi
  have z := l.a i hi
  rw [tiltA,add_mul,p.add,p.add,p.scale,mul_comm w.x,p.product _ _
    (fun j hj => p.tilt_low_x f g _ (hj.trans hi)),p.tilt_low_x f g _ hi] at z
  linear_combination z/4

include f g in
theorem tilt_resonance (s : p.slots.b = 0) (l : p.Initially 2)
    (e : p.coeff 2 w.tiltS = 0) : p.coeff 2 w.tiltB = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  change p.coeff 2 w.s = 0 at s
  rw [tiltS,mul_assoc 2 w.a,mul_comm w.a,p.sub,p.add,p.scale,p.scale,
    p.product _ _ (p.tilt_low_a f g l),map_sub,map_one,g.a,map_sub,map_one,map_zero,s] at e
  rw [tiltB,p.sub,p.add,p.num 2 2 (by decide)]
  linear_combination e/2

include f g ht in
theorem tilt_four (slot : 16*p.slots.a+p.slots.x^2 = 0)
    (l : p.Initially 4) (m : p.coeff 4 w.tiltP = 0) :
    p.coeff 4 w.tiltA = 0 ∧ p.coeff 4 w.tiltS = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have t : p.Initially 2 := ⟨fun i e => l.a i (by omega),fun i e => l.b i (by omega),
    fun i e => l.s i (by omega)⟩
  have low := p.tilt_low_x f g
  have before := p.tilt_low_a f g t
  have E : p.coeff 4 (w.x*w.a) = p.coeff 2 w.x*p.coeff 2 w.a := by
    have e : Finset.HasAntidiagonal.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := rfl
    have x₀ : PowerSeries.coeff 0 (p.φ w.x) = 0 := low 0 (by decide)
    have x₁ : PowerSeries.coeff 1 (p.φ w.x) = 0 := low 1 (by decide)
    have a₀ : PowerSeries.coeff 0 (p.φ w.a) = 0 := before 0 (by decide)
    have a₁ : PowerSeries.coeff 1 (p.φ w.a) = 0 := before 1 (by decide)
    simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,x₀,x₁,a₀,a₁]
  have x : p.φ (D w.x) = p.φ (w.x^2+2*w.x+w.x*w.tiltB) := by
    rw [p.dx f]
    simp only [rate,tiltB,map_add,map_pow,map_mul,map_sub,map_ofNat,ht]
    ring
  have u := p.deriv w.x 4
  rw [x] at u
  change p.coeff 4 (w.x^2+2*w.x+w.x*w.tiltB) = (4:ℕ)*p.coeff 4 w.x at u
  rw [p.add,p.add,p.square low,p.scale,p.product _ _ l.b,g.x,map_zero,Nat.cast_ofNat] at u
  have b := l.a 2 (by decide)
  rw [tiltA,p.add,p.product _ _ before,map_add,map_ofNat,g.x,map_add,map_zero,map_ofNat] at b
  have a : p.coeff 4 w.tiltA = 0 := by
    change 16*p.coeff 4 w.a+p.coeff 2 w.x^2 = 0 at slot
    rw [tiltA,add_mul,p.add,p.add,p.scale,E]
    linear_combination slot/4-u/2+p.coeff 2 w.x*b/4
  let P := -16*w.a^2+34*w.a*w.x-24*w.a-45*w.x^2+78*w.x-120
  let Q := 2*(8*w.a^2*w.x-4*w.a^2+16*w.a*w.b*w.x-8*w.a*w.b+7*w.a*w.x^2+48*w.a*w.x-
    144*w.a-4*w.b^2+7*w.b*w.x^2+2*w.b*w.x-8*w.b+w.x^2-50*w.x+32)
  let T := 8*(-(w.s+2*w.b)+2*w.a^2+5*w.a+w.b*w.x+5*w.b-3*w.x-16)
  change p.coeff 4 (P*w.tiltA+Q*w.tiltB+T*w.tiltS) = 0 at m
  rw [p.add,p.add,p.product _ _ l.a,p.product _ _ l.b,p.product _ _ l.s,a,mul_zero] at m
  have q : χ Q = 0 := by norm_num [Q,map_ofNat,g.x,g.b,g.a]
  have r : χ T = -48 := by norm_num [T,map_ofNat,g.x,g.b,g.a,g.s]
  rw [q,r,map_zero,map_neg,map_ofNat] at m
  exact ⟨a,by linear_combination -m/48⟩

include f g ht hy in
theorem tilt_match (slot : 16*p.slots.a+p.slots.x^2 = 0)
    (spin : p.slots.b = 0) (m : p.coeff 4 w.tiltP = 0) : p.Tilt := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have t := p.tilt_laws f ht hy
  have all (n) : p.coeff n w.tiltA = 0 ∧ p.coeff n w.tiltB = 0 ∧ p.coeff n w.tiltS = 0 := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have l : p.Initially n := ⟨fun i e => (ih i e).1,fun i e => (ih i e).2.1,fun i e => (ih i e).2.2⟩
      obtain ⟨a,s,b⟩ := p.tilt_leading g t l
      have u : p.coeff n w.tiltA = 0 ∧ p.coeff n w.tiltS = 0 := by
        by_cases h : n = 4
        · subst n
          exact p.tilt_four f g ht slot l m
        have h' : (n:K)-4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
        exact ⟨(mul_eq_zero.mp a).resolve_left h',(mul_eq_zero.mp s).resolve_left h'⟩
      refine ⟨u.1,?_,u.2⟩
      by_cases h : n = 2
      · subst n
        exact p.tilt_resonance f g spin l u.2
      rw [u.1,u.2,neg_zero,mul_zero,add_zero] at b
      exact (mul_eq_zero.mp b).resolve_left (mul_ne_zero two_ne_zero
        (sub_ne_zero.mpr (by exact_mod_cast h)))
  have a : p.φ w.tiltA = 0 := by ext n; rw [map_zero]; exact (all n).1
  have b : p.φ w.tiltB = 0 := by ext n; rw [map_zero]; exact (all n).2.1
  have s : p.φ w.tiltS = 0 := by ext n; rw [map_zero]; exact (all n).2.2
  refine ⟨by rw [map_sub,map_one,ht,sub_self],hy,a,b,?_⟩
  simp only [tiltA,tiltS,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] at a s ⊢
  linear_combination (4+p.φ w.x)^2*s+
    (2*(4+p.φ w.x)*(1-p.φ w.a)+2*p.φ w.x)*a

end Trace
end
end QS.RankTransverse.V.Fast.Angle.Chart
