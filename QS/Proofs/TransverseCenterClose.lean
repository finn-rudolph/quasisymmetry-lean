module

public import QS.Proofs.TransverseCenterLow
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Finish all-order series comparisons from the finite pressure
conditions and the two exceptional curve exclusions. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

namespace Trace

variable (p : Trace w D χ K)

theorem constant_case (g : w.Star χ) (f : w.Rules D) (t : w.Third D)
    (x : p.slots.x = 0) (y : p.slots.y = 0) (b : p.slots.b = 0) (v : p.slots.v = 0)
    (a : p.slots.a = 0) : False := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have hx := p.moving_x f g x
  have hy : p.φ w.y = 0 := p.atRate (n := 2) (p.dy f) (by norm_num [map_ofNat,g.x,g.a]) y
  have ht : p.φ (w.t-1) = 0 := by
    refine p.atRate (n := 4) (p.dt f) (by norm_num [map_ofNat,g.t,g.b]) ?_
    rw [p.sub,show ∀ i, p.coeff i 1 = PowerSeries.coeff i (p.φ 1) from fun _ => rfl,map_one,PowerSeries.coeff_one,ite_eq_right (by decide),sub_zero]
    exact v
  rw [map_sub,map_one,sub_eq_zero] at ht
  have low := p.low f g t
  have r : 16*p.slots.a+p.slots.y^2 = 0 := by rw [a,y]; ring
  have d : p.slots.discr = 0 := by rw [QS.ParticularAlg.Fast.Branch.Signed.Slots.discr,v,b]; ring
  have A₀ : χ w.speedA = ((4:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.a,g.b,g.t]
  have S₀ : χ w.speedS = ((4:ℕ):ℂ) := by norm_num [speedS,map_ofNat,g.b,g.t,g.y]
  obtain ⟨s,q⟩ := low.spin x r d
  obtain ⟨ha,hs,_⟩ := p.errors f hx (p.check A₀ (low.radial x r)) (p.check S₀ s) (p.check S₀ q)
  have he : p.φ (D (w.b-2)) = p.φ w.b*p.φ (w.b-2) := by
    have e := ha
    have j := hs
    simp only [errA,errS,map_sub,map_add,map_mul,map_ofNat,map_pow,hy] at e j
    rw [map_sub,show D 2 = 0 from D.map_natCast 2,sub_zero,f.db]
    simp only [map_sub,map_mul,map_ofNat,ht]
    apply mul_left_cancel₀ (by norm_num : (16:PowerSeries K) ≠ 0)
    linear_combination j - 4*p.φ w.b*e
  have hb : p.φ (w.b-2) = 0 := by
    apply p.atRate (n := 2) he (by rw [g.b]; norm_num)
    have h := p.b_low f g hx 2 (by decide) (by decide)
    change p.coeff 2 w.s = 0 at b
    change p.coeff 2 w.y = 0 at y
    rw [b,y] at h
    rw [p.sub,p.num 2 2 (by decide)]
    linear_combination h/4
  rw [map_sub,map_ofNat,sub_eq_zero] at hb
  exact p.impossible hx (by rw [g.t,map_one,ht]) ha (by rw [g.b,map_ofNat,hb]) hs
    (by rw [g.y,map_zero,hy])

end Trace

structure Pressure (w : Chart A) (D : Derivation ℂ A A) : Prop where
  third : w.Third D
  products : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Star χ → p.slots.Products ∧ p.slots.Axes
  tilt : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Star χ → p.slots.x ≠ 0 → p.slots.y = 0 →
    16*p.slots.a+p.slots.x^2 = 0 → p.slots.v = 0 → p.slots.b = 0 → False
  extra : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Star χ → p.slots.x = 0 → p.slots.y = 0 →
    p.slots.b = 0 → p.slots.v ≠ 0 → p.slots.a = p.slots.v → False
  middle : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Side χ 2 → p.coeff 1 w.x ≠ 0 ∧ ∃ d : K,
      p.coeff 1 w.x^3*(6784*d+5809) = 0 ∧ p.coeff 1 w.x^3*(197504*d+239499) = 0
  right : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Side χ 3 → p.coeff 2 w.x = 0 ∧ 51*p.coeff 2 w.y^3 = 0

theorem Pressure.tests (r : w.Pressure D) (f : w.Rules D) : w.Tests D where
  middle := r.third.middle f
  first p g := by
    obtain ⟨a,b⟩ := r.products p g
    exact ⟨a,b,p.low f g r.third,r.tilt p g,r.extra p g,p.constant_case g f r.third⟩
  second p _ := ⟨fun g hx => p.rim_error f hx r.third g,r.middle p,r.right p,
    fun g hx => p.right_errors f hx r.third g⟩

end
end QS.RankTransverse.V.Fast.Angle.Chart
