module

public import QS.Proofs.TransverseCenterOdd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! On the right side at zero tilt the derivative of M suffices.
Compare at degrees 2, 4 and 6 of the rate-one parameter. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

structure Right : Prop where
  side : w.Side χ 3
  laws : w.Rules D
  x : p.φ w.x = 0
  pressure : w.Third D

theorem base (v : A) : p.coeff 0 v = algebraMap ℂ K (χ v) := p.value _
theorem numeral (k : ℕ) [k.AtLeastTwo] {i : ℕ} (hi : 0 < i) :
    p.coeff i (OfNat.ofNat k) = 0 := p.num k i hi
theorem unit {i : ℕ} (hi : 0 < i) : p.coeff i 1 = 0 := by
  rw [coeff,map_one,PowerSeries.coeff_one,ite_eq_right hi.ne']

namespace Right

variable {p} (r : p.Right)

include r

theorem two (v z : A) :
    p.coeff 2 (v*z) = p.coeff 0 v*p.coeff 2 z+p.coeff 2 v*p.coeff 0 z := by
  have j : PowerSeries.coeff 1 (p.φ v) = 0 :=
    p.right_odd r.side r.laws 1 (by decide) _
  have f : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,f,Finset.sum_insert,j]

theorem four (v z : A) :
    p.coeff 4 (v*z) = p.coeff 0 v*p.coeff 4 z+p.coeff 2 v*p.coeff 2 z+p.coeff 4 v*p.coeff 0 z := by
  have j (v : A) : PowerSeries.coeff 1 (p.φ v) = 0 :=
    p.right_odd r.side r.laws 1 (by decide) _
  have f : Finset.HasAntidiagonal.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,f,Finset.sum_insert,j,add_assoc]

theorem six (v z : A) :
    p.coeff 6 (v*z) = p.coeff 0 v*p.coeff 6 z+p.coeff 2 v*p.coeff 4 z+
      p.coeff 4 v*p.coeff 2 z+p.coeff 6 v*p.coeff 0 z := by
  have j (v : A) : PowerSeries.coeff 1 (p.φ v) = 0 :=
    p.right_odd r.side r.laws 1 (by decide) _
  have m : PowerSeries.coeff 3 (p.φ v) = 0 :=
    p.right_odd r.side r.laws 3 (by decide) _
  have f : Finset.HasAntidiagonal.antidiagonal (6:ℕ) =
      {(0,6),(1,5),(2,4),(3,3),(4,2),(5,1),(6,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,f,Finset.sum_insert,j,m,add_assoc]

theorem field (n : ℕ) :
    (n:K)*p.coeff n w.y = p.coeff n (2*(1-w.a)*w.y) ∧
    (n:K)*p.coeff n w.errA = p.coeff n (w.speedA*w.errA) ∧
    (n:K)*p.coeff n w.b = p.coeff n (w.s-(w.a-w.b*w.t)*w.b) ∧
    (n:K)*p.coeff n w.errS = p.coeff n (w.speedS*w.errS+w.link*w.errA) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have a := p.axis r.x r.laws.core.1
  have s := p.axis r.x r.laws.core.2
  rw [map_mul,map_ofNat,map_sub] at a s
  have A := sub_eq_zero.mp ((mul_eq_zero.mp a).resolve_left (by norm_num))
  have S := sub_eq_zero.mp ((mul_eq_zero.mp s).resolve_left (by norm_num))
  have y : p.φ (D w.y) = p.φ (2*(1-w.a)*w.y) := by
    rw [r.laws.dy]; simp only [map_mul,map_sub,r.x,sub_zero]
  unfold coeff
  rw [← p.deriv,← p.deriv,← p.deriv,← p.deriv,y,A,S,r.laws.db]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem t (n : ℕ) (h : 0 < n) (l : n < 6) : p.coeff n w.t = 0 := by
  have e := p.below (m := 6) (p.dt r.laws)
    (by norm_num [map_ofNat,r.side.t,r.side.b]) n l
  rwa [p.sub,p.unit h,sub_zero] at e

theorem law (n : ℕ) (l : n < 10) : p.coeff n w.pressure = 0 := by
  have e := p.axis r.x r.pressure
  rw [map_sub,map_mul,sub_eq_zero] at e
  exact p.below (m := 10) e
    (by norm_num [speedP,rate,map_ofNat,r.side.a,r.side.b,r.side.t]) n l

-- The first comparison includes the linear part of all three pressure factors.
set_option maxHeartbeats 850000 in
theorem first :
    4*p.coeff 2 w.a = p.coeff 2 w.y ∧ 4*p.coeff 2 w.b = -11*p.coeff 2 w.y ∧
    p.coeff 2 w.s = 9*p.coeff 2 w.y := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨y,_,b,_⟩ := r.field 2
  have h := r.law 2 (by decide)
  have t := r.t 2 (by decide) (by decide)
  have g := r.side
  simp (disch := decide) only [Chart.pressure,factorA,factorQ,factorS,errA,errQ,errS,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,r.two,p.num,p.unit,p.base,
    map_mul,map_neg,map_add,map_sub,map_one,map_ofNat,g.a,g.b,g.s,g.y,g.t,t,
    Nat.cast_ofNat,mul_zero,zero_mul,add_zero,zero_add] at y b h
  have a : 4*p.coeff 2 w.a = p.coeff 2 w.y := by linear_combination -y/2
  have v : 4*p.coeff 2 w.b = -11*p.coeff 2 w.y := by
    linear_combination -(h+128*b+896*a)/192
  exact ⟨a,v,by linear_combination (3*a-3*v)/4-b⟩

-- The second comparison only needs the four field equations.
set_option maxHeartbeats 600000 in
theorem second :
    p.coeff 4 w.a = -9*p.coeff 2 w.y^2/16 ∧ p.coeff 4 w.b = 39*p.coeff 2 w.y^2/16 ∧
    p.coeff 4 w.s = -99*p.coeff 2 w.y^2/8 ∧ p.coeff 4 w.y = -5*p.coeff 2 w.y^2/4 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨y,a,b,s⟩ := r.field 4
  have t := r.t 2 (by decide) (by decide)
  have u := r.t 4 (by decide) (by decide)
  have g := r.side
  have A : p.coeff 2 w.a = p.coeff 2 w.y/4 := by linear_combination r.first.1/4
  have B : p.coeff 2 w.b = -11*p.coeff 2 w.y/4 := by linear_combination r.first.2.1/4
  simp (disch := decide) only [speedA,speedS,link,errA,errS,pow_two,p.add,p.sub,p.minus,
    r.two,r.four,p.num,p.unit,p.base,map_mul,map_neg,map_add,map_sub,map_one,map_ofNat,
    g.a,g.b,g.s,g.y,g.t,t,u,A,B,r.first.2.2,Nat.cast_ofNat,
    mul_zero,zero_mul,add_zero,zero_add] at y a b s
  have v : p.coeff 4 w.y = -5*p.coeff 2 w.y^2/4 := by linear_combination (y+a)/6
  have e : p.coeff 4 w.a = -9*p.coeff 2 w.y^2/16 := by linear_combination (4*v-y)/8
  have f : p.coeff 4 w.b = 39*p.coeff 2 w.y^2/16 := by
    linear_combination (s+32*b-96*e+8*v)/64
  exact ⟨e,f,by linear_combination 3*e-f-b,v⟩


-- The third comparison expands the products in the pressure polynomial through degree six.
set_option maxHeartbeats 2500000 in
theorem cubic : p.coeff 2 w.y^3 = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨y,a,b,s⟩ := r.field 6
  have h := r.law 6 (by decide)
  have t := r.t 2 (by decide) (by decide)
  have u := r.t 4 (by decide) (by decide)
  have g := r.side
  have A : p.coeff 2 w.a = p.coeff 2 w.y/4 := by linear_combination r.first.1/4
  have B : p.coeff 2 w.b = -11*p.coeff 2 w.y/4 := by linear_combination r.first.2.1/4
  obtain ⟨e₄,f₄,s₄,v₄⟩ := r.second
  simp (disch := decide) only [Chart.pressure,factorA,factorQ,factorS,speedA,speedS,link,
    errA,errQ,errS,pow_succ _ 2,pow_two,p.add,p.sub,p.minus,r.two,r.four,r.six,
    p.num,p.unit,p.base,map_mul,map_neg,map_add,map_sub,map_one,map_ofNat,
    g.a,g.b,g.s,g.y,g.t,t,u,A,B,r.first.2.2,e₄,f₄,s₄,v₄,Nat.cast_ofNat,
    mul_zero,zero_mul,add_zero,zero_add] at y a b s h
  have v : p.coeff 6 w.y = 3*p.coeff 2 w.y^3/2 := by linear_combination (2*y+a)/16
  have e : p.coeff 6 w.a = 29*p.coeff 2 w.y^3/32 := by linear_combination (6*v-y)/8
  have f : p.coeff 6 w.b = 3*p.coeff 6 w.t-37*p.coeff 2 w.y^3/32 := by
    linear_combination (s+64*b-192*e+16*v)/256
  have k : p.coeff 6 w.s = -6*p.coeff 6 w.t+137*p.coeff 2 w.y^3/8 := by
    linear_combination 3*e+f-b
  linear_combination (h+3968*e+384*f-128*k+1216*v)/816

end Right
end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
