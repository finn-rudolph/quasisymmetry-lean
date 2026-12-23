module

public import QS.Proofs.TransverseCenterMiddle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Odd coefficients needed for the degree-three expansion at the right side.
A first odd coefficient obeys the linear equations even in the presence
of lower even coefficients. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart.Trace

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K] (p : Trace w D χ K)

theorem odd_product {n : ℕ} (hn : Odd n)
    (low : ∀ i < n, Odd i → ∀ v, p.coeff i v = 0) (x y : A) :
    p.coeff n (x*y) = algebraMap ℂ K (χ x)*p.coeff n y+algebraMap ℂ K (χ y)*p.coeff n x := by
  let f (z : A) := z-algebraMap ℂ A (χ z)
  have scalar (k : ℂ) : p.coeff n (algebraMap ℂ A k) = 0 := by
    rw [coeff,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_right hn.pos.ne']
  have z (x) : p.coeff 0 (f x) = 0 := by
    unfold f
    rw [coeff,p.value,map_sub,χ.commutes,show algebraMap ℂ ℂ = RingHom.id ℂ from rfl,
      RingHom.id_apply,sub_self,map_zero]
  have e : p.coeff n (f x*f y) = 0 := by
    rw [coeff,map_mul,PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have r : i+j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    change p.coeff i (f x)*p.coeff j (f y) = 0
    rcases i.eq_zero_or_pos with rfl|a
    · rw [z,zero_mul]
    rcases j.eq_zero_or_pos with rfl|b
    · rw [z,mul_zero]
    have h : Odd i ∨ Odd j := by
      rw [Nat.odd_iff,Nat.odd_iff]
      rw [Nat.odd_iff] at hn
      omega
    rcases h with g|g
    · rw [low i (by omega) g,zero_mul]
    rw [low j (by omega) g,mul_zero]
  have u (a : ℂ) (z : A) :
      p.coeff n (algebraMap ℂ A a*z) = algebraMap ℂ K a*p.coeff n z := by
    rw [coeff,map_mul,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C_mul]; rfl
  unfold f at e
  rw [sub_mul,mul_sub,mul_comm x (algebraMap ℂ A (χ y)),p.sub,p.sub,u,u,p.sub,scalar] at e
  linear_combination e

theorem right_odd (g : w.Side χ 3) (f : w.Rules D)
    (n : ℕ) (hn : Odd n) : ∀ z, p.coeff n z = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have prod := p.odd_product hn ih
    have ne (m : ℕ) (e : Even m) : (n:K)-m ≠ 0 := by
      apply sub_ne_zero.mpr
      intro h
      rw [Nat.cast_injective h] at hn
      exact (Nat.not_even_iff_odd.mpr hn) e
    have n₂ : (n:K)-2 ≠ 0 := by simpa using ne 2 (by decide)
    have n₆ : (n:K)-6 ≠ 0 := by simpa using ne 6 (by decide)
    have n' : (n:K)+2 ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
    have num (k : ℕ) [k.AtLeastTwo] : p.coeff n (OfNat.ofNat k) = 0 := p.num k _ hn.pos
    have scalar (k : ℂ) : p.coeff n (algebraMap ℂ A k) = 0 := by
      rw [coeff,p.φ.commutes,PowerSeries.algebraMap_apply,PowerSeries.coeff_C,ite_eq_right hn.pos.ne']
    have one : p.coeff n 1 = 0 := by simpa using scalar 1
    have d (v : A) : (n:K)*p.coeff n v = p.coeff n (D v) := (p.deriv _ _).symm
    have x : p.coeff n w.x = 0 := by
      have ex := congrArg (PowerSeries.coeff n) (p.dx f)
      rw [← map_mul] at ex
      change p.coeff n (D w.x) = p.coeff n ((w.x-w.rate)*w.x) at ex
      rw [← d,prod] at ex
      simp only [rate,map_sub,map_mul,g.x,g.a,g.b,g.t,map_one,map_ofNat,map_zero] at ex
      exact (mul_eq_zero.mp (show ((n:K)-2)*p.coeff n w.x = 0 by
        linear_combination ex)).resolve_left n₂
    have c : p.coeff n w.c = 0 := by rw [coeff,p.c,map_zero]
    have l : p.coeff n w.l = 0 := by rw [coeff,p.l,map_zero]
    have ht := d w.t
    have hy := d w.y
    have hb := d w.b
    rw [f.dt] at ht
    rw [f.dy] at hy
    rw [f.db] at hb
    have axis {z : A} (hz : w.AxisIdeal z) : p.coeff n z = 0 := by
      obtain ⟨i,j,k,rfl⟩ := hz
      simp only [p.add,prod,x,c,l,g.x,g.c,g.l,map_zero,mul_zero,zero_mul,add_zero]
    have ha := axis f.core.1
    have hs := axis f.core.2
    rw [prod,num,map_ofNat,mul_zero,add_zero,p.sub] at ha hs
    have a := sub_eq_zero.mp ((mul_eq_zero.mp ha).resolve_left (by norm_num))
    have s := sub_eq_zero.mp ((mul_eq_zero.mp hs).resolve_left (by norm_num))
    have A₀ : χ w.errA = 0 := by norm_num [errA,map_ofNat,g.a,g.y]
    have S₀ : χ w.errS = 0 := by norm_num [errS,map_ofNat,g.s,g.b,g.t,g.y]
    have L₀ : χ w.link = 0 := by norm_num [link,map_ofNat,g.a,g.s,g.b,g.t,g.y]
    rw [← d,prod,A₀,map_zero,zero_mul,add_zero] at a
    rw [← d,p.add,prod,prod,A₀,S₀,L₀,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero] at s
    simp only [speedA,speedS,errA,errS,pow_two,p.add,p.sub,prod,num,one,map_mul,map_add,map_neg,
      map_sub,map_one,map_ofNat,map_zero,g.x,g.t,g.b,g.a,g.y,g.s,x] at a s ht hy hb
    have T : p.coeff n w.t = 0 := (mul_eq_zero.mp (show ((n:K)-6)*p.coeff n w.t = 0 by
      linear_combination ht)).resolve_left n₆
    have A : 4*p.coeff n w.a+p.coeff n w.y = 0 := (mul_eq_zero.mp
      (show ((n:K)-2)*(4*p.coeff n w.a+p.coeff n w.y) = 0 by linear_combination a)).resolve_left n₂
    have Y : p.coeff n w.y = 0 := (mul_eq_zero.mp
      (show ((n:K)+2)*p.coeff n w.y = 0 by linear_combination hy+2*A)).resolve_left n'
    have U : p.coeff n w.a = 0 := by linear_combination (A-Y)/4
    rw [T,Y] at s
    rw [T,U] at hb
    have M : 16*p.coeff n w.s+48*p.coeff n w.b = 0 :=
      (mul_eq_zero.mp (show ((n:K)-2)*(16*p.coeff n w.s+48*p.coeff n w.b) = 0 by
        linear_combination s)).resolve_left n₂
    have B : p.coeff n w.b = 0 := (mul_eq_zero.mp
      (show ((n:K)-2)*p.coeff n w.b = 0 by linear_combination hb+M/16)).resolve_left n₂
    have S : p.coeff n w.s = 0 := by linear_combination M/16-3*B
    refine w.induction (fun z => p.coeff n z = 0) ?_ ?_ scalar x T U B S Y c l
    · intro i j m r; rw [p.add,m,r,add_zero]
    intro i j m r; rw [prod,m,r,mul_zero,mul_zero,add_zero]

end
end QS.RankTransverse.V.Fast.Angle.Chart.Trace
