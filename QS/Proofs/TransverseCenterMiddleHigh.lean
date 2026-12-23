module

public import QS.Proofs.TransverseCenterMiddleCubic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The fourth slot forces the angular coordinate to move.
The pole relation therefore makes the undifferentiated quartic
vanish. Its sixth and seventh slots prescribe incompatible values
for the same profile coefficient. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

open QS.ParticularAlg.Fast.Branch.Signed

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

theorem four_mul_slot (x y : A) :
    p.coeff 4 (x*y) = p.coeff 0 x*p.coeff 4 y+p.coeff 1 x*p.coeff 3 y+p.coeff 2 x*p.coeff 2 y+
      p.coeff 3 x*p.coeff 1 y+p.coeff 4 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (4:ℕ) =
      {(0,4),(1,3),(2,2),(3,1),(4,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

theorem five_mul_slot (x y : A) :
    p.coeff 5 (x*y) = p.coeff 0 x*p.coeff 5 y+p.coeff 1 x*p.coeff 4 y+p.coeff 2 x*p.coeff 3 y+
      p.coeff 3 x*p.coeff 2 y+p.coeff 4 x*p.coeff 1 y+p.coeff 5 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (5:ℕ) =
      {(0,5),(1,4),(2,3),(3,2),(4,1),(5,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

theorem six_mul_slot (x y : A) :
    p.coeff 6 (x*y) = p.coeff 0 x*p.coeff 6 y+p.coeff 1 x*p.coeff 5 y+p.coeff 2 x*p.coeff 4 y+
      p.coeff 3 x*p.coeff 3 y+p.coeff 4 x*p.coeff 2 y+p.coeff 5 x*p.coeff 1 y+
      p.coeff 6 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (6:ℕ) =
      {(0,6),(1,5),(2,4),(3,3),(4,2),(5,1),(6,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

theorem seven_mul_slot (x y : A) :
    p.coeff 7 (x*y) = p.coeff 0 x*p.coeff 7 y+p.coeff 1 x*p.coeff 6 y+p.coeff 2 x*p.coeff 5 y+
      p.coeff 3 x*p.coeff 4 y+p.coeff 4 x*p.coeff 3 y+p.coeff 5 x*p.coeff 2 y+
      p.coeff 6 x*p.coeff 1 y+p.coeff 7 x*p.coeff 0 y := by
  have e : Finset.HasAntidiagonal.antidiagonal (7:ℕ) =
      {(0,7),(1,6),(2,5),(3,4),(4,3),(5,2),(6,1),(7,0)} := rfl
  simp [coeff,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,add_assoc]

variable {p} {e k r : ℂ}

namespace Section

variable (q : p.Section e k r) (g : w.Side χ 2) (hx : p.coeff 1 w.x ≠ 0)

include q in
theorem angular (n : ℕ) :
    p.coeff n (D w.t) = p.coeff n (w.b*(w.t^2-1)) := by rw [q.rules.dt]

include q g hx

-- At the angular resonance the pressure slot replaces the t equation.
set_option maxHeartbeats 8500000 in
theorem fourth :
    let X := p.coeff 1 w.x
    p.coeff 4 w.x = 724061*X^4/81408 ∧
    p.coeff 4 w.t = -96111505*X^4/414203904 ∧
    p.coeff 4 w.a = -5997973145*X^4/3313631232 ∧
    p.coeff 4 w.b = -8291147687*X^4/3313631232 ∧
    p.coeff 4 w.s = -5335619131*X^4/828407808 ∧
    p.coeff 4 w.y = 150794359*X^4/25887744 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 4
  have m := q.before_middle g 4 (by decide)
  simp (disch := decide) only [polynomial,remainder,six,four,
    QS.RankTransverse.V.Fast.Angle.Signed.correction,M.shift,R,O,H,N,qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.four_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,q.fixed g hx,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y m
  ring_nf at x u v j y m
  dsimp only
  exact ⟨by linear_combination x/3,
    by linear_combination -137*x/72-59*u/144-49*v/12-5*j/32-385*y/144-7*m/288,
    by linear_combination -x/9+u/36+y/72,
    by linear_combination -157*x/36-19*u/18-53*v/6-17*j/48-443*y/72-m/18,
    by linear_combination 109*x/36+23*u/36+13*v/2+13*j/48+329*y/72+m/24,
    by linear_combination 4*x/9+u/18+5*y/18⟩

theorem moving : p.slots.v ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  change p.coeff 4 w.t ≠ 0
  rw [(q.fourth g hx).2.1]
  exact div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hx)) (by norm_num)

-- After the resonance only the field equations are needed to determine each slot.
set_option maxHeartbeats 4700000 in
theorem fifth :
    let X := p.coeff 1 w.x
    p.coeff 5 w.x = 205027828883*X^5/13254524928 ∧
    p.coeff 5 w.t = -2210564615*X^5/6627262464 ∧
    p.coeff 5 w.a = -1929276672427*X^5/989671194624 ∧
    p.coeff 5 w.b = -57524836937173*X^5/9755330347008 ∧
    p.coeff 5 w.s = -266068061101*X^5/26842497024 ∧
    p.coeff 5 w.y = 1643852688991*X^5/371126697984 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 5
  have t := q.angular 5
  simp (disch := decide) only [qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.four_mul_slot,p.five_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,q.fixed g hx,q.fourth g hx,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y t
  ring_nf at x t u v j y
  dsimp only
  exact ⟨by linear_combination x/4,by linear_combination t,
    by linear_combination -x/14+5*u/224+y/112,
    by linear_combination -x/184+36*t/23-51*u/736+8*v/23+j/552-7*y/368,
    by linear_combination -99*x/644-20*t/23-121*u/1288-7*v/23+j/276-13*y/644,
    by linear_combination 2*x/7+u/28+3*y/14⟩

-- The sixth field slot is nonsingular, even though the same pressure slot is resonant.
set_option maxHeartbeats 6500000 in
theorem sixth :
    let X := p.coeff 1 w.x
    p.coeff 6 w.x = 13804134009755*X^6/533494628352 ∧
    p.coeff 6 w.t = -498722599445*X^6/1404979642368 ∧
    p.coeff 6 w.a = -12291869486723809*X^6/7238455117479936 ∧
    p.coeff 6 w.b = -435263227494960611*X^6/41017912332386304 ∧
    p.coeff 6 w.s = -2061980843946055457*X^6/123053736997158912 ∧
    p.coeff 6 w.y = 491107269225971*X^6/904806889684992 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 6
  have t := q.angular 6
  simp (disch := decide) only [qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.four_mul_slot,p.five_mul_slot,p.six_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,q.fixed g hx,q.fourth g hx,q.fifth g hx,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y t
  ring_nf at x t u v j y
  dsimp only
  exact ⟨by linear_combination x/5,by linear_combination t/2,
    by linear_combination -x/20+3*u/160+y/160,
    by linear_combination -x/340+10*t/17-31*u/680+9*v/34+j/816-7*y/680,
    by linear_combination -37*x/340-4*t/17-27*u/272-7*v/34+j/272-5*y/272,
    by linear_combination x/5+u/40+7*y/40⟩

variable (hm : p.φ (w.polynomial D e k r) = 0)

include hm

-- Compare the first slot in which the fourth profile coefficient enters.
set_option maxHeartbeats 15000000 in
theorem pressure_six :
    6918051729250385920*algebraMap ℂ K k-4769121094480487103 = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have m : p.coeff 6 (w.polynomial D e k r) = 0 := by rw [coeff,hm,map_zero]
  simp (disch := decide) only [polynomial,remainder,six,four,
    QS.RankTransverse.V.Fast.Angle.Signed.correction,M.shift,R,O,H,N,qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.four_mul_slot,p.five_mul_slot,p.six_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,q.fixed g hx,q.fourth g hx,q.fifth g hx,q.sixth g hx,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at m
  refine (mul_eq_zero.mp (show p.coeff 1 w.x^6*(6918051729250385920*algebraMap ℂ K k-4769121094480487103) = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
  linear_combination -25880349447815168*m

-- Eliminate the six field entries linearly from the seventh pressure slot.
set_option maxHeartbeats 20000000 in
theorem pressure_seven :
    45065572574682863960064*algebraMap ℂ K k-7466755488658184806097 = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  obtain ⟨x,u,v,j,y⟩ := q.field 7
  have t := q.angular 7
  have m : p.coeff 7 (w.polynomial D e k r) = 0 := by rw [coeff,hm,map_zero]
  simp (disch := decide) only [polynomial,remainder,six,four,
    QS.RankTransverse.V.Fast.Angle.Signed.correction,M.shift,R,O,H,N,qForm,sForm,rate,
    pow_succ _ 2,pow_two,p.add,p.sub,p.minus,p.deriv_slot,p.one_mul_slot,p.two_mul_slot,p.three_mul_slot,
    p.four_mul_slot,p.five_mul_slot,p.six_mul_slot,p.seven_mul_slot,
    p.c_slot,p.num,p.unit,p.scalar_slot,p.base,p.zero_deriv,map_mul,map_sub,map_add,map_neg,
    map_ofNat,map_one,map_zero,Nat.cast_ofNat,Nat.cast_one,Nat.cast_zero,
    χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,RingHom.id_apply,
    g.a,g.b,g.y,g.t,g.s,g.x,g.c,q.t g,q.first g,q.second g,q.third g,q.fixed g hx,q.fourth g hx,q.fifth g hx,q.sixth g hx,
    mul_zero,zero_mul,add_zero,zero_add,sub_zero,one_mul,mul_one] at x u v j y t m
  ring_nf at x t u v j y m
  refine (mul_eq_zero.mp (show p.coeff 1 w.x^7*(45065572574682863960064*algebraMap ℂ K k-7466755488658184806097) = 0 from ?_)).resolve_left (pow_ne_zero _ hx)
  linear_combination -175158205062813057024*(m+3096*x/6-960*t/3+
    9840*(-x/27+7*u/432+y/216)+
    1392*(-x/564+44*t/141-73*u/2256+10*v/47+j/1128-7*y/1128)+
    1200*(-103*x/1269-4*t/47-985*u/10152-7*v/47+j/282-79*y/5076)+
    252*(4*x/27+u/54+4*y/27))/5

theorem exclude_middle : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have a := q.pressure_six g hx hm
  have b := q.pressure_seven g hx hm
  have h : algebraMap ℂ K k = 4769121094480487103/6918051729250385920 := by
    linear_combination a/6918051729250385920
  rw [h] at b
  norm_num at b

end Section
end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
