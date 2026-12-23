module

public import QS.Proofs.TransverseCenterOuter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Initial and secondary decisions from the finite pressure tests.
Here n is the Euler exponent. At the star and the right side the slot index is n/2 in the
half-exponent convention. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

namespace Trace

variable (p : Trace w D χ K)

def slots : QS.ParticularAlg.Fast.Branch.Signed.Slots K :=
  ⟨p.coeff 2 w.x,p.coeff 2 w.y,p.coeff 2 w.s,p.coeff 4 w.t,p.coeff 4 w.a⟩

structure Low : Prop where
  radial : p.slots.x = 0 → 16*p.slots.a+p.slots.y^2 = 0 → p.coeff 4 w.errA = 0
  spin : p.slots.x = 0 → 16*p.slots.a+p.slots.y^2 = 0 → p.slots.discr = 0 →
    p.coeff 4 w.errS = 0 ∧ p.coeff 4 w.errQ = 0
  circle : p.slots.x = 0 → p.slots.y = 0 → p.slots.b ≠ 0 → p.coeff 2 w.b ≠ 0
  line : ∀ θ : ℂ, p.slots.x = 0 → 16*p.slots.a+p.slots.y^2 = 0 → p.slots.v = 0 →
    (θ = 1 ∨ θ = 0 ∨ θ = -1) → 2*p.slots.b+(1+algebraMap ℂ K θ)*p.slots.y = 0 →
    p.coeff 2 (w.errLine (algebraMap ℂ A θ)) = 0 ∧ p.coeff 4 (w.errSpin (algebraMap ℂ A θ)) = 0

structure Special : Prop where
  tilt : p.slots.x ≠ 0 → p.slots.y = 0 → 16*p.slots.a+p.slots.x^2 = 0 →
    p.slots.v = 0 → p.slots.b = 0 → False
  extra : p.slots.x = 0 → p.slots.y = 0 → p.slots.b = 0 → p.slots.v ≠ 0 →
    p.slots.a = p.slots.v → False
  zero : p.slots.x = 0 → p.slots.y = 0 → p.slots.b = 0 → p.slots.v = 0 →
    p.slots.a = 0 → False

theorem check {n : ℕ} {r z : A} (hr : χ r = n) (h : p.coeff n z = 0) : Check χ p r z := by
  intro i hi
  rwa [← Nat.cast_injective (hr.symm.trans hi)]

theorem first [Algebra.FiniteType ℂ A] (g : w.Star χ) (f : w.Rules D)
    (prod : p.slots.Products) (axes : p.slots.Axes) (low : p.Low) (special : p.Special) :
    w.Landing D (RingHom.ker p.φ) ∨ ∃ ψ, w.Secondary ψ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have x (e : p.slots.x = 0) : p.φ w.x = 0 := by
    refine p.atRate (n := 2) (p.dx f) ?_ e
    norm_num [rate,g.x,g.a,g.b,g.t]
  have radial : χ w.speedA = ((4:ℕ):ℂ) := by norm_num [speedA,map_ofNat,g.a,g.b,g.t]
  have spin : χ w.speedS = ((4:ℕ):ℂ) := by norm_num [speedS,map_ofNat,g.b,g.t,g.y]
  have err (hx : p.slots.x = 0) (ha : 16*p.slots.a+p.slots.y^2 = 0)
      (hd : p.slots.discr = 0) :
      p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0 := by
    obtain ⟨s,q⟩ := low.spin hx ha hd
    exact p.errors f (x hx) (p.check radial (low.radial hx ha)) (p.check spin s) (p.check spin q)
  rcases p.slots.choose prod axes with ⟨hx,hy,ha,ht,hb⟩|⟨hx,hy,ha,ht,hd⟩|
    ⟨θ,hx,hy,ha,ht,hθ,hb⟩|⟨hx,hy,hb,ha,ht⟩|⟨hx,hy,hb,ht,ha⟩|⟨hx,hy,hb,ht,ha⟩
  · exact (special.tilt hx hy ha ht hb).elim
  · refine .inl (p.landing (x hx) (p.varying (by decide : 0 < 4) ht) ?_ (err hx ha hd))
    intro e
    exact hy (by change PowerSeries.coeff 2 (p.φ w.y) = 0; rw [e,map_zero])
  · have t : p.φ (w.t-1) = 0 := by
      apply p.atRate (n := 4) (p.dt f)
      · norm_num [map_ofNat,g.t,g.b]
      change PowerSeries.coeff 4 (p.φ (w.t-1)) = 0
      rw [map_sub,map_one,map_sub,PowerSeries.coeff_one,ite_eq_right (by decide),sub_zero]
      exact ht
    have a : p.φ w.errA = 0 := by
      refine p.atRate ?_ radial (low.radial hx ha)
      have e := p.axis (x hx) f.core.1
      rw [map_mul,map_ofNat,map_sub,map_mul] at e
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))
    obtain ⟨b,s⟩ := low.line θ hx ha ht hθ hb
    exact .inr (p.line f (x hx) t hy a θ hθ (p.line_error g f (x hx) t a θ hθ b s))
  · have y : p.φ w.y = 0 := by
      refine p.atRate (n := 2) (p.dy f) ?_ hy
      norm_num [map_ofNat,g.x,g.a]
    refine .inr (p.circle (x hx) y (low.circle hx hy hb) (err hx (by rw [ha,hy]; ring) ?_))
    rw [QS.ParticularAlg.Fast.Branch.Signed.Slots.discr,hy,add_zero,← pow_two]
    exact ht
  · exact (special.extra hx hy hb ht ha).elim
  exact (special.zero hx hy hb ht ha).elim

structure Later : Prop where
  rim : w.Rim χ → p.φ w.x = 0 → p.coeff 2 w.errA = 0
  middle : w.Side χ 2 → p.coeff 1 w.x ≠ 0 ∧ ∃ d : K,
    p.coeff 1 w.x^3*(6784*d+5809) = 0 ∧ p.coeff 1 w.x^3*(197504*d+239499) = 0
  right : w.Side χ 3 → p.coeff 2 w.x = 0 ∧ 51*p.coeff 2 w.y^3 = 0
  errors : w.Side χ 3 → p.φ w.x = 0 → p.coeff 2 w.y = 0 →
    p.coeff 2 w.errA = 0 ∧ p.coeff 2 w.errS = 0 ∧ p.coeff 2 w.errQ = 0

theorem second (g : w.Secondary χ) (f : w.Rules D) (test : p.Later) :
    w.Landing D (RingHom.ker p.φ) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  rcases g with h|h|h|h
  · have hx : p.φ w.x = 0 := by
      apply p.atRate (n := 0) (p.dx f)
      · norm_num [rate,h.x,h.a,h.b]
      rw [coeff,p.value,h.x,map_zero]
    have a : χ w.speedA = ((2:ℕ):ℂ) := by norm_num [speedA,map_ofNat,h.a,h.b]
    have s : χ w.speedS = ((0:ℕ):ℂ) := by norm_num [speedS,map_ofNat,h.b,h.y]
    refine p.rim f h hx (p.errors f hx (p.check a (test.rim h hx)) (p.check s ?_) (p.check s ?_))
    · rw [coeff,p.value]; norm_num [errS,map_ofNat,h.s,h.b,h.y]
    have e : χ w.errQ = 0 := by
      simp only [errQ,map_sub,map_mul,map_add,map_pow,map_ofNat,h.b,h.y]
      linear_combination 32*h.t
    rw [coeff,p.value,e,map_zero]
  · exact p.left f h
  · obtain ⟨hx,d,h₁,h₂⟩ := test.middle h
    have e := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ hx)
    have j := (mul_eq_zero.mp h₂).resolve_left (pow_ne_zero _ hx)
    have hd : d = -5809/6784 := by linear_combination e/6784
    rw [hd] at j
    norm_num at j
  obtain ⟨x,y⟩ := test.right h
  have hx : p.φ w.x = 0 := p.atRate (p.dx f) (by norm_num [rate,h.x,h.t,h.a,h.b]) x
  have hy : p.coeff 2 w.y = 0 := eq_zero_of_pow_eq_zero
    ((mul_eq_zero.mp y).resolve_left (by norm_num))
  obtain ⟨A,S,Q⟩ := test.errors h hx hy
  have a : χ w.speedA = ((2:ℕ):ℂ) := by norm_num [speedA,map_ofNat,h.a,h.b,h.t]
  have s : χ w.speedS = ((2:ℕ):ℂ) := by norm_num [speedS,map_ofNat,h.b,h.y,h.t]
  exact p.outer f h hx (p.errors f hx (p.check a A) (p.check s S) (p.check s Q))

end Trace

structure Tests (w : Chart A) (D : Derivation ℂ A A) : Prop where
  middle : w.Middle D
  first : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Star χ → p.slots.Products ∧ p.slots.Axes ∧ p.Low ∧ p.Special
  second : ∀ {K : Type} [Field K] [Algebra ℂ K] {χ : A →ₐ[ℂ] ℂ}
    (p : Trace w D χ K), w.Secondary χ → p.Later

theorem select [IsDomain A] [Algebra.FiniteType ℂ A] (dim : Two A)
    (cn : w.c ≠ 0) (f : w.Rules D) (test : w.Tests D) (g : w.Star χ) :
    ∃ P, w.Landing D P := by
  have e : w.l*w.y*(1-w.t^2) ≠ 0 := f.norm ▸ pow_ne_zero 2 cn
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul e)
  have hl := left_ne_zero_of_mul (left_ne_zero_of_mul e)
  have ht : w.t-1 ≠ 0 := by
    intro ht
    apply e
    rw [sub_eq_zero.mp ht]
    ring
  obtain ⟨K,hK,aK,⟨p⟩⟩ := Site.trace (show w.Site χ from .inl g) f dim test.middle hl hy ht
  obtain ⟨prod,axes,low,special⟩ := test.first p g
  rcases p.first g f prod axes low special with h|⟨ψ,hψ⟩
  · exact ⟨_,h⟩
  obtain ⟨F,hF,aF,⟨q⟩⟩ := Site.trace (show w.Site ψ from .inr hψ) f dim test.middle hl hy ht
  exact ⟨_,q.second hψ f (test.second q hψ)⟩

end
end QS.RankTransverse.V.Fast.Angle.Chart
