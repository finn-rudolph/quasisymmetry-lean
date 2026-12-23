module

public import QS.Proofs.TransverseCenterClose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! At the middle side every nonconstant solution has nonzero
first tilt coefficient. This part uses just the linear pressure equation. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

structure First (n : ℕ) : Prop where
  pos : 0 < n
  low : ∀ i, 0 < i → i < n → ∀ v, p.coeff i v = 0

namespace First

variable {p} {n : ℕ} (a : p.First n)

include a

theorem scalar (c : ℂ) : p.coeff n (algebraMap ℂ A c) = 0 := by
  rw [coeff,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_right a.pos.ne']

theorem num (k : ℕ) [k.AtLeastTwo] : p.coeff n (OfNat.ofNat k) = 0 := p.num k n a.pos
theorem one : p.coeff n 1 = 0 := by simpa using a.scalar 1
theorem prod (x y : A) :
    p.coeff n (x*y) = algebraMap ℂ K (χ x)*p.coeff n y+algebraMap ℂ K (χ y)*p.coeff n x := by
  have h : ∀ i < n, p.coeff i (y-algebraMap ℂ A (χ y)) = 0 := by
    intro i hi
    rcases i.eq_zero_or_pos with rfl|e
    · rw [coeff,p.value,map_sub,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,
        RingHom.id_apply,sub_self,map_zero]
    exact a.low i e hi _
  have g := p.product x _ h
  have u : p.coeff n (x*algebraMap ℂ A (χ y)) = algebraMap ℂ K (χ y)*p.coeff n x := by
    rw [mul_comm,coeff,map_mul,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul]; rfl
  rw [mul_sub,p.sub,u,p.sub,a.scalar,sub_zero] at g
  exact sub_eq_iff_eq_add.mp g

end First

theorem initial : ∃ n, p.First n ∧ ∃ x, p.coeff n x ≠ 0 := by
  classical
  have e : ∃ n, 0 < n ∧ ∃ x, p.coeff n x ≠ 0 := by
    obtain ⟨x,n,h,k⟩ := p.moves
    exact ⟨n,h,x,k⟩
  obtain ⟨h,k⟩ := Nat.find_spec e
  exact ⟨_,⟨h,fun i hi lt v => by
    by_contra hv
    exact Nat.find_min e lt ⟨hi,v,hv⟩⟩,k⟩

theorem mid_linear [CharZero K] (n : ℕ) (t a b s y : K)
    (ht : (n:K)*t = 4*t)
    (hy : (n:K)*y = 8*a)
    (ha : (n:K)*(4*a+y) = 4*a+y)
    (hb : (n:K)*b = -2*a+3*b+s+4*t)
    (hs : (n:K)*(16*s+48*b-48*t) = 16*(2*b+4*t+y)-36*(4*a+y))
    (hr : ((n:K)-6)*(-1728*a-624*y-384*s-704*b+896*t) = 0) :
    t = 0 ∧ a = 0 ∧ b = 0 ∧ s = 0 ∧ y = 0 := by
  by_cases e : n = 1
  · subst n
    simp only [Nat.cast_one] at *
    have T : t = 0 := by linear_combination -ht/3
    subst t
    have Y : y = 8*a := by linear_combination hy
    subst y
    have B : b = 21*a := by linear_combination -(hs+16*hb)/16
    subst b
    have S : s = -40*a := by linear_combination -hb
    subst s
    have Z : a = 0 := by linear_combination hr/30720
    simp [Z]
  have A : a = 0 := by
    have q : ((n:K)-1)*((n:K)+2)*a = 0 := by
      linear_combination ((n:K)*ha-((n:K)-1)*hy)/4
    have h : (n:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    have h' : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    exact (mul_eq_zero.mp q).resolve_left (mul_ne_zero h h')
  subst a
  have Y : y = 0 := by
    have h : (n:K)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast e)
    exact (mul_eq_zero.mp (show ((n:K)-1)*y = 0 by linear_combination ha)).resolve_left h
  subst y
  by_cases e₄ : n = 4
  · subst n
    simp only [Nat.cast_ofNat] at hb hs hr
    have B : 7*b = 16*t := by linear_combination (hs+64*hb)/32
    have S : s = b-4*t := by linear_combination -hb
    subst s
    have T : t = 0 := by linear_combination (7*hr-2176*B)/768
    have Z : b = 0 := by linear_combination (B+16*T)/7
    simp [Z,T]
  have T : t = 0 := (mul_eq_zero.mp (show ((n:K)-4)*t = 0 by
    linear_combination ht)).resolve_left (sub_ne_zero.mpr (by exact_mod_cast e₄))
  subst t
  have B : b = 0 := by
    have hn : n^2 ≠ 2 := by
      rcases n with _|(_|k)
      · decide
      · decide
      rw [pow_two]; nlinarith
    have q : ((n:K)^2-2)*b = 0 := by linear_combination hs/16+(n:K)*hb
    exact (mul_eq_zero.mp q).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hn))
  subst b
  have S : s = 0 := by linear_combination -hb
  simp [S]

theorem minus (n : ℕ) (z : A) : p.coeff n (-z) = -p.coeff n z := by
  rw [coeff,map_neg,map_neg]; rfl

-- Expand the differential of the three pressure factors at the middle site.
set_option maxHeartbeats 600000 in
theorem middle_moving (f : w.Rules D) (q : w.Third D) (g : w.Side χ 2) :
    p.coeff 1 w.x ≠ 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  intro hz
  have hx : p.φ w.x = 0 := p.atRate (n := 1) (p.dx f)
    (by norm_num [rate,map_ofNat,g.x,g.b,g.a,g.t]) hz
  obtain ⟨n,k,z,hz⟩ := p.initial
  have x : p.coeff n w.x = 0 := by rw [coeff,hx,map_zero]
  have c : p.coeff n w.c = 0 := by rw [coeff,p.c,map_zero]
  have l : p.coeff n w.l = 0 := by rw [coeff,p.l,map_zero]
  have d (v : A) : (n:K)*p.coeff n v = p.coeff n (D v) := (p.deriv _ _).symm
  have ht := d w.t
  have hy := d w.y
  have hb := d w.b
  rw [f.dt] at ht
  rw [f.dy] at hy
  rw [f.db] at hb
  have A₀ : χ w.errA = 0 := (show w.Site χ from .inr (.inr (.inr (.inl g)))).err
  have S₀ : χ w.errS = 16 := by norm_num [errS,map_ofNat,g.s,g.b,g.t,g.y]
  have Q₀ : χ w.errQ = -16 := by norm_num [errQ,map_ofNat,g.t,g.b,g.y]
  have P₀ : χ w.pressure = 0 := by
    norm_num [pressure,A₀,S₀,Q₀,factorS,factorQ,map_ofNat,g.t,g.b,g.s,g.y]
  have FA : χ w.factorA = -432 := by
    norm_num [factorA,map_ofNat,g.t,g.a,g.b,g.s,g.y]
  have ha := p.axis hx f.core.1
  have hs := p.axis hx f.core.2
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  rw [map_mul,map_ofNat,map_sub] at ha hs
  have a := congrArg (PowerSeries.coeff n)
    (sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (by norm_num)))
  have s := congrArg (PowerSeries.coeff n)
    (sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by norm_num)))
  change p.coeff n (D w.errA) = p.coeff n (w.speedA*w.errA) at a
  change p.coeff n (D w.errS) = p.coeff n (w.speedS*w.errS+w.link*w.errA) at s
  rw [← d,k.prod,A₀,map_zero,zero_mul,add_zero] at a
  rw [← d,p.add,k.prod,k.prod,A₀,map_zero,zero_mul,add_zero,S₀] at s
  have h := p.onAxis hx q n
  rw [k.prod,P₀,map_zero,zero_mul,add_zero,pressure,p.add,p.add,k.prod,A₀,
    map_zero,zero_mul,add_zero,FA,k.prod,k.prod,S₀,Q₀] at h
  simp only [speedP,rate,factorQ,factorS,speedA,speedS,link,errA,errQ,errS,pow_two,
    p.add,p.sub,p.minus,k.prod,k.num,k.one,map_mul,map_add,map_neg,map_sub,map_one,
    map_zero,map_ofNat,g.x,g.t,g.b,g.a,g.y,g.s,x] at a s h ht hb hy
  obtain ⟨t,a,b,v,y⟩ := mid_linear n (p.coeff n w.t) (p.coeff n w.a) (p.coeff n w.b)
    (p.coeff n w.s) (p.coeff n w.y) (by linear_combination ht)
    (by linear_combination hy) (by linear_combination a) (by linear_combination hb)
    (by linear_combination s) (by linear_combination h)
  apply hz
  refine w.induction (fun z => p.coeff n z = 0) ?_ ?_ k.scalar x t a b v y c l z
  · intro i j m r; rw [p.add,m,r,add_zero]
  intro i j m r; rw [k.prod,m,r,mul_zero,mul_zero,add_zero]

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
