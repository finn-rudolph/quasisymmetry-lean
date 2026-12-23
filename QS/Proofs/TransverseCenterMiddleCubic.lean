module

public import QS.Proofs.TransverseCenterSectionRows
public import QS.Proofs.TransverseCenterCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! M through degree three at the middle site. The profile coefficient
is (2-e) in the two field equations. We keep it in the quartic as well. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

theorem one_mul_slot (x y : A) :
    p.coeff 1 (x*y) = p.coeff 0 x*p.coeff 1 y+p.coeff 1 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (1:ℕ) = {(0,1),(1,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert]

theorem two_mul_slot (x y : A) :
    p.coeff 2 (x*y) = p.coeff 0 x*p.coeff 2 y+p.coeff 1 x*p.coeff 1 y+
      p.coeff 2 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (2:ℕ) = {(0,2),(1,1),(2,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

theorem three_mul_slot (x y : A) :
    p.coeff 3 (x*y) = p.coeff 0 x*p.coeff 3 y+p.coeff 1 x*p.coeff 2 y+
      p.coeff 2 x*p.coeff 1 y+p.coeff 3 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (3:ℕ) = {(0,3),(1,2),(2,1),(3,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

theorem deriv_slot (n : ℕ) (u : A) :
    p.coeff n (D u) = (n:K)*p.coeff n u := p.deriv u n

theorem c_slot (n : ℕ) : p.coeff n w.c = 0 := by rw [coeff,p.c,map_zero]

theorem scalar_slot (k : ℂ) (i : ℕ) (hi : 0 < i) :
    p.coeff i (algebraMap ℂ A k) = 0 := by
  rw [coeff,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_right hi.ne']

include p in
theorem zero_deriv (u : A) : χ (D u) = 0 := by
  apply (algebraMap ℂ K).injective
  rw [← p.base,p.deriv_slot,Nat.cast_zero,zero_mul,map_zero]

variable {p} {e k r : ℂ}

namespace Section

variable (q : p.Section e k r) (g : w.Side χ 2)

include q in
theorem field (n : ℕ) :
    p.coeff n (D w.x) = p.coeff n ((w.x-w.rate)*w.x) ∧
    p.coeff n (8*D w.a+qForm w.x w.t w.a w.b w.y (algebraMap ℂ A (2-e))) = 0 ∧
    p.coeff n (D w.b) = p.coeff n (w.s-w.rate*w.b) ∧
    p.coeff n (24*D w.s+sForm w.x w.t w.a w.b w.s w.y (algebraMap ℂ A (2-e)) (D w.a)) = 0 ∧
    p.coeff n (D w.y) = p.coeff n (2*(1-w.x-w.a)*w.y) := by
  unfold coeff
  rw [p.dx q.rules,map_mul p.φ (w.x-w.rate),q.rules.db,q.rules.dy,
    p.boundary q.q,p.boundary q.s,map_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

include q g

theorem t (i : ℕ) (hi : 0 < i) (lt : i < 4) : p.coeff i w.t = 0 := by
  have a := p.below (m := 4) (p.dt q.rules) (by norm_num [map_ofNat,g.t,g.b]) i lt
  rwa [p.sub,p.unit hi,sub_zero] at a


-- The first comparison of M fixes the otherwise undetermined radial coefficient.
set_option maxHeartbeats 1500000 in
theorem first :
    p.coeff 1 w.a = -21*p.coeff 1 w.x/32 ∧ p.coeff 1 w.b = 23*p.coeff 1 w.x/32 ∧
    p.coeff 1 w.s = -11*p.coeff 1 w.x/4 ∧ p.coeff 1 w.y = 11*p.coeff 1 w.x/4 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨_,u,v,j,_⟩ := q.field 1
  have m := q.before_middle g 1 (by decide)
  simp (disch := decide) only [polynomial,remainder,six,four,
    QS.RankTransverse.V.Fast.Angle.Signed.correction,M.shift,R,O,H,N,qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at u v j m
  ring_nf at u v j m
  exact ⟨by linear_combination 11*u/256+v/96-j/768-m/4608,
    by linear_combination 359*u/256-121*v/32-53*j/768-7*m/1536,
    by linear_combination -87*u/32+79*v/12+13*j/96+5*m/576,
    by linear_combination -5*u/32+v/12-j/96-m/576⟩

-- Compare all five field equations in the second slot after inserting the first one.
set_option maxHeartbeats 1500000 in
theorem second :
    let d := algebraMap ℂ K (2-e)
    let X := p.coeff 1 w.x
    p.coeff 2 w.x = 19*X^2/8 ∧
    p.coeff 2 w.a = X^2*(64*d-217)/256 ∧
    p.coeff 2 w.b = -X^2*(1536*d+1061)/512 ∧
    p.coeff 2 w.s = X^2*(1792*d-313)/512 ∧
    p.coeff 2 w.y = X^2*(128*d+661)/128 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 2
  simp (disch := decide) only [qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y
  ring_nf at x u v j y
  dsimp only
  rw [map_sub,map_ofNat]
  exact ⟨by linear_combination x,
    by linear_combination -x/2+u/16+y/16,
    by linear_combination -x/4-9*u/8+5*v/2+j/48-7*y/8,
    by linear_combination -3*x/4+5*u/4-7*v/2-j/48+y,
    by linear_combination 2*x+u/4+3*y/4⟩

-- One further comparison of each field equation, including the free profile d.
set_option maxHeartbeats 2300000 in
theorem third :
    let d := algebraMap ℂ K (2-e)
    let X := p.coeff 1 w.x
    p.coeff 3 w.x = -X^3*(1664*d-3477)/1024 ∧
    p.coeff 3 w.a = X^3*(301952*d+19237)/163840 ∧
    p.coeff 3 w.b = -X^3*(2102144*d+1863237)/229376 ∧
    p.coeff 3 w.s = X^3*(415616*d+162381)/40960 ∧
    p.coeff 3 w.y = -X^3*(2176*d-110269)/20480 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 3
  simp (disch := decide) only [qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y
  ring_nf at x u v j y
  dsimp only
  rw [map_sub,map_ofNat]
  exact ⟨by linear_combination x/2,
    by linear_combination -x/5+3*u/80+y/40,
    by linear_combination -x/28-29*u/112+6*v/7+j/168-y/8,
    by linear_combination -2*x/5+3*u/40-v+y/20,
    by linear_combination 4*x/5+u/10+2*y/5⟩

-- The third slot of the complete corrected quartic gives a single profile factor.
set_option maxHeartbeats 5000000 in
theorem cubic :
    p.coeff 1 w.x^3*(6784*algebraMap ℂ K (2-e)+5809) = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have m := q.before_middle g 3 (by decide)
  simp (disch := decide) only [polynomial,remainder,six,four,
    QS.RankTransverse.V.Fast.Angle.Signed.correction,M.shift,R,O,H,N,qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at m
  rw [map_sub,map_ofNat]
  linear_combination -896*m/9

theorem fixed (x : p.coeff 1 w.x ≠ 0) : algebraMap ℂ K e = 19377/6784 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have f := (mul_eq_zero.mp (q.cubic g)).resolve_left (pow_ne_zero _ x)
  rw [map_sub,map_ofNat] at f
  linear_combination -f/6784

end Section
end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
