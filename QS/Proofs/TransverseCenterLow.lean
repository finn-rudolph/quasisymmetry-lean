module

public import QS.Proofs.TransverseCenterThird
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The low coefficients at the star. The leading third pressure
equation suffices to determine the fourth spin error. No fourth
coefficient of b has to be chosen. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)
  (f : w.Rules D) (g : w.Star χ) (hx : p.φ w.x = 0)

theorem below {z r : A} {m : ℕ} (hd : p.φ (D z) = p.φ r * p.φ z)
    (hr : χ r = m) : ∀ i < m, p.coeff i z = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro i hi
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    have e := p.deriv z i
    rw [hd,← map_mul] at e
    change p.coeff i (r*z) = i*p.coeff i z at e
    rw [p.product _ _ (fun j hj => ih _ hj (hj.trans hi)),hr,map_natCast] at e
    exact (mul_eq_mul_right_iff.mp e).resolve_left (Nat.cast_injective.ne hi.ne')

theorem square {z : A} (hz : ∀ i < 2, p.coeff i z = 0) : p.coeff 4 (z^2) = (p.coeff 2 z)^2 := by
  have h₀ : PowerSeries.coeff 0 (p.φ z) = 0 := hz 0 (by decide)
  have h₁ : PowerSeries.coeff 1 (p.φ z) = 0 := hz 1 (by decide)
  have e : Finset.HasAntidiagonal.antidiagonal (4:ℕ) = {(0,4),(1,3),(2,2),(3,1),(4,0)} := rfl
  simp [coeff,pow_two,map_mul,PowerSeries.coeff_mul,e,Finset.sum_insert,h₀,h₁]

include g f in
theorem moving_x (x : p.slots.x = 0) : p.φ w.x = 0 :=
  p.atRate (n := 2) (p.dx f) (by norm_num [rate,g.x,g.a,g.b,g.t]) x

include f g in
theorem y_low : ∀ i < 2, p.coeff i w.y = 0 :=
  p.below (p.dy f) (by norm_num [map_ofNat,g.x,g.a])

include f g in
theorem t_low : ∀ i < 4, p.coeff i (w.t-1) = 0 :=
  p.below (p.dt f) (by norm_num [map_ofNat,g.t,g.b])

include f g hx in
theorem star_before : p.Before 4 :=
  p.before f hx (by norm_num [speedA,map_ofNat,g.b,g.a,g.t])
    (.inl (by norm_num [speedS,map_ofNat,g.b,g.t,g.y]))

include f g hx in
theorem y_square : 4*p.coeff 4 w.y = (p.coeff 2 w.y)^2 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have e : p.φ (2*D w.y) = p.φ (4*w.y+w.y^2-w.y*w.errA) := by
    simp only [f.dy,errA,map_add,map_mul,map_sub,map_one,map_ofNat,map_pow,hx]
    ring
  have j := congrArg (PowerSeries.coeff 4) e
  change p.coeff 4 (2*D w.y) = p.coeff 4 (4*w.y+w.y^2-w.y*w.errA) at j
  rw [p.scale,p.sub,p.add,p.scale,p.square (p.y_low f g),
    p.product _ _ (p.star_before f g hx).a,g.y,map_zero,zero_mul] at j
  have hd : p.coeff 4 (D w.y) = 4*p.coeff 4 w.y := by
    simpa only [coeff,Nat.cast_ofNat] using p.deriv w.y 4
  rw [hd] at j
  linear_combination j

include f g hx in
theorem b_low (i : ℕ) (hi : 0 < i) (hi' : i ≤ 2) :
    4*p.coeff i w.b = -2*p.coeff i w.s-p.coeff i w.y := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have hy : ∀ j < i, p.coeff j w.y = 0 := fun j hj => p.y_low f g _ (hj.trans_le hi')
  have ht : ∀ j < i, p.coeff j (w.t-1) = 0 := fun j hj => p.t_low f g _ (by omega)
  have s := (p.star_before f g hx).s i (by omega)
  rw [errS,p.sub,p.scale,p.sub,
    show (4*w.y-32)*w.b = 4*(w.b*w.y)-32*w.b by ring,
    p.sub,p.scale,p.product _ _ hy,p.scale,
    show w.t*(w.y^2+16*w.y) = (w.y^2+16*w.y)*(w.t-1)+w.y*w.y+16*w.y by ring,
    p.add,p.add,p.product _ _ ht,p.t_low f g _ (by omega),mul_zero,p.product _ _ hy,p.scale,
    g.b,g.y,map_zero,map_ofNat] at s
  linear_combination s/8

include f g hx in
theorem b_first : p.coeff 1 w.b = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have y := p.y_low f g 1 (by decide)
  have b := p.b_low f g hx 1 (by decide) (by decide)
  rw [y] at b
  have a := (p.star_before f g hx).a 1 (by decide)
  rw [errA,p.add,p.scale,y] at a
  have az : ∀ i < 1, p.coeff i w.a = 0 := by
    intro i hi; rw [show i = 0 by omega,coeff,p.value,g.a,map_zero]
  have bz : ∀ i < 1, p.coeff i (w.b-2) = 0 := by
    intro i hi
    rw [show i = 0 by omega,coeff,p.value,map_sub,map_ofNat,g.b,sub_self,map_zero]
  have e : p.coeff 1 (D w.b) = p.coeff 1 w.b := by
    simpa only [coeff,Nat.cast_one,one_mul] using p.deriv w.b 1
  rw [f.db,show w.s-(w.a-w.b*w.t)*w.b =
    w.s-w.b*w.a+w.b^2*(w.t-1)+(w.b+2)*(w.b-2)+4 by ring,
    p.add,p.add,p.add,p.sub,p.product _ _ az,
    p.product _ _ (fun j hj => p.t_low f g j (by omega)),p.t_low f g 1 (by decide),
    p.product _ _ bz,p.sub,p.num 2 1 (by decide),p.num 4 1 (by decide),
    map_add,map_ofNat,g.b,map_add,map_ofNat,mul_zero] at e
  linear_combination e + a/2 - b/2

include f g hx in
theorem conic_four : p.coeff 4 w.errQ = -4*p.slots.discr := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have t₁ (i : ℕ) (hi : 0 < i) : p.coeff i (w.t-1) = p.coeff i w.t := by
    rw [p.sub,show ∀ i, p.coeff i 1 = PowerSeries.coeff i (p.φ 1) from fun _ => rfl,map_one,PowerSeries.coeff_one,ite_eq_right hi.ne',sub_zero]
  have tb : ∀ i < 2, p.coeff i (w.b-2*w.t) = 0 := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [coeff,p.value,map_sub,map_mul,map_ofNat,g.t,g.b,mul_one,sub_self,map_zero]
    have t := p.t_low f g 1 (by decide)
    rw [t₁ _ (by decide)] at t
    rw [p.sub,p.scale,p.b_first f g hx,t,mul_zero,sub_zero]
  have t := p.t_low f g 2 (by decide)
  rw [t₁ _ (by decide)] at t
  have e : χ ((3*w.y^2+16*w.y+32)*(w.t+1)) = 64 := by norm_num [g.y,g.t,map_ofNat]
  rw [errQ,show (3*w.y^2+16*w.y+32)*w.t^2-2*(w.y+4)^2 =
    (3*w.y^2+16*w.y+32)*(w.t+1)*(w.t-1)+w.y^2 by ring,
    p.sub,p.scale,p.square tb,p.sub,p.scale,t,p.add,p.product _ _ (p.t_low f g),
    p.square (p.y_low f g),t₁ _ (by decide),e,map_ofNat]
  have b := p.b_low f g hx 2 (by decide) (by decide)
  unfold QS.ParticularAlg.Fast.Branch.Signed.Slots.discr slots
  dsimp only
  linear_combination (4*p.coeff 2 w.b-2*p.coeff 2 w.s-p.coeff 2 w.y)*b

include f g in
theorem low (t : w.Third D) : p.Low := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  have ha (x : p.slots.x = 0) (a : 16*p.slots.a+p.slots.y^2 = 0) : p.coeff 4 w.errA = 0 := by
    rw [errA,p.add,p.scale]
    change 16*p.coeff 4 w.a+p.coeff 2 w.y^2 = 0 at a
    linear_combination (a+p.y_square f g (p.moving_x f g x))/4
  have hs (x : p.slots.x = 0) (a : 16*p.slots.a+p.slots.y^2 = 0) :
      p.coeff 4 w.errS = 4*p.slots.discr := by
    have e := p.star_errors f (p.moving_x f g x) t g
    rw [ha x a,p.conic_four f g (p.moving_x f g x)] at e
    linear_combination e
  refine ⟨ha,?_,?_,?_⟩
  · intro x a d
    rw [hs x a,p.conic_four f g (p.moving_x f g x),d]
    simp
  · intro x y b e
    have h := p.b_low f g (p.moving_x f g x) 2 (by decide) (by decide)
    change p.coeff 2 w.y = 0 at y
    rw [y,e] at h
    apply b
    change p.coeff 2 w.s = 0
    linear_combination h/2
  intro θ x a v _ b
  have k := p.moving_x f g x
  have e := p.b_low f g k 2 (by decide) (by decide)
  have hscalar (j : ℂ) (z : A) (i : ℕ) :
      p.coeff i (algebraMap ℂ A j*z) = algebraMap ℂ K j*p.coeff i z := by
    rw [coeff,map_mul,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul]; rfl
  change 2*p.coeff 2 w.s+(1+algebraMap ℂ K θ)*p.coeff 2 w.y = 0 at b
  constructor
  · rw [errLine,p.sub,p.scale,p.sub,p.num 2 2 (by decide),hscalar]
    linear_combination e-b
  rw [errSpin,p.sub,hs x a,show 1-(algebraMap ℂ A θ)^2 =
      algebraMap ℂ A (1-θ^2) by rw [map_sub,map_one,map_pow],hscalar,p.square (p.y_low f g),
      map_sub,map_pow,map_one,QS.ParticularAlg.Fast.Branch.Signed.Slots.discr,v]
  change 4*(16*0-p.coeff 2 w.s*(p.coeff 2 w.s+p.coeff 2 w.y))-
    (1-(algebraMap ℂ K θ)^2)*p.coeff 2 w.y^2 = 0
  linear_combination -(2*p.coeff 2 w.s+(1-algebraMap ℂ K θ)*p.coeff 2 w.y)*b

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
