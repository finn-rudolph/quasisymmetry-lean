module

public import QS.Proofs.TransverseCenterModes
import Mathlib.Tactic.Ring

/-! An invariant series on the section. Only resonant slots of the
three angular errors need testing on this series. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Chart

open QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {w : Chart A} {D : Derivation ℂ A A} {χ : A →ₐ[ℂ] ℂ}
  {K : Type} [Field K] [Algebra ℂ K]

structure Trace (w : Chart A) (D : Derivation ℂ A A) (χ : A →ₐ[ℂ] ℂ)
    (K : Type) [Field K] [Algebra ℂ K] where
  φ : A →ₐ[ℂ] PowerSeries K
  deriv : ∀ z n, PowerSeries.coeff n (φ (D z)) = (n:K) * PowerSeries.coeff n (φ z)
  value : ∀ z, PowerSeries.coeff 0 (φ z) = algebraMap ℂ K (χ z)
  moves : ∃ z n, 0 < n ∧ PowerSeries.coeff n (φ z) ≠ 0
  c : φ w.c = 0
  l : φ w.l = 0

theorem Site.trace [IsDomain A] [Algebra.FiniteType ℂ A]
    (g : w.Site χ) (f : w.Rules D) (dim : Two A) (m : w.Middle D)
    (hl : w.l ≠ 0) (hy : w.y ≠ 0) (ht : w.t-1 ≠ 0) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℂ K), Nonempty (Trace w D χ K) := by
  obtain ⟨K,hK,aK,a,hc,he⟩ := g.saddle f dim (g.rates f dim m) hl hy ht
  refine ⟨K,hK,aK,⟨⟨a.φ,a.deriv,?_,a.moves,hc,he⟩⟩⟩
  intro z
  have eq := a.center (z-algebraMap ℂ A (χ z)) (by
    change χ _ = 0
    rw [map_sub,χ.commutes]; exact sub_self _)
  rw [map_sub,a.φ.commutes,map_sub,PowerSeries.algebraMap_apply,
    PowerSeries.coeff_C,ite_eq_left rfl,sub_eq_zero] at eq
  exact eq

namespace Trace

variable (p : Trace w D χ K) (f : w.Rules D) {n : ℕ} {z r : A}

def coeff (n : ℕ) (z : A) := PowerSeries.coeff n (p.φ z)

theorem stable (z : A) (h : p.φ z = 0) : p.φ (D z) = 0 := by
  ext n; rw [p.deriv,h,map_zero,mul_zero]

theorem varying (hn : 0 < n) (h : p.coeff n z ≠ 0) :
    ∀ c : ℂ, p.φ (z-algebraMap ℂ A c) ≠ 0 := by
  intro c e
  rw [map_sub,sub_eq_zero,p.φ.commutes,PowerSeries.algebraMap_apply] at e
  apply h
  rw [coeff,e,PowerSeries.coeff_C,ite_eq_right hn.ne']

theorem zero (hd : p.φ (D z) = p.φ r * p.φ z)
    (test : ∀ n : ℕ, χ r = n → p.coeff n z = 0) : p.φ z = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have e := p.deriv z n
    rw [hd,PowerSeries.coeff_mul,Finset.sum_eq_single_of_mem (0,n)
      (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))] at e
    · by_contra hn
      apply hn
      apply test
      apply (algebraMap ℂ K).injective
      rw [map_natCast]
      exact mul_right_cancel₀ hn ((congrArg (· * PowerSeries.coeff n (p.φ z))
        (p.value r).symm).trans e)
    intro k hk he
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
    have hlt : k.2 < n := by
      by_contra! h
      exact he (Prod.ext (by omega) (by omega))
    rw [ih _ hlt,mul_zero]

theorem atRate (hd : p.φ (D z) = p.φ r*p.φ z) (hr : χ r = n)
    (h : p.coeff n z = 0) : p.φ z = 0 := by
  apply p.zero hd
  intro i hi
  rwa [← Nat.cast_injective (hr.symm.trans hi)]

include f in
theorem dx : p.φ (D w.x) = p.φ (w.x-w.rate)*p.φ w.x := by
  obtain ⟨a,b,e⟩ := f.dx
  rw [sub_eq_iff_eq_add.mp e,map_add,map_add,map_mul,map_mul,map_mul,p.c,p.l]
  ring

include f in
theorem dt : p.φ (D (w.t-1)) = p.φ (w.b*(w.t+1))*p.φ (w.t-1) := by
  rw [map_sub,D.map_one_eq_zero,sub_zero,f.dt,map_mul,map_mul,map_sub,map_pow,
    map_add,map_sub,map_one]
  ring

include f in
theorem dy : p.φ (D w.y) = p.φ (2*(1-w.x-w.a))*p.φ w.y := by rw [f.dy,map_mul]

theorem axis (hx : p.φ w.x = 0) (h : w.AxisIdeal z) : p.φ z = 0 := by
  obtain ⟨a,b,c,rfl⟩ := h
  simp [hx,p.c,p.l]

def Check (χ : A →ₐ[ℂ] ℂ) (p : Trace w D χ K) (r z : A) :=
  ∀ n : ℕ, χ r = n → p.coeff n z = 0

include f in
theorem errors (hx : p.φ w.x = 0)
    (a : Check χ p w.speedA w.errA) (s : Check χ p w.speedS w.errS)
    (q : Check χ p w.speedS w.errQ) :
    p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0 := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ (PowerSeries K)).injective
  have ha : p.φ w.errA = 0 := by
    refine p.zero ?_ a
    have e := p.axis hx f.core.1
    rw [map_mul,map_ofNat,map_sub,map_mul] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))
  have hs : p.φ w.errS = 0 := by
    refine p.zero ?_ s
    have e := p.axis hx f.core.2
    rw [map_mul,map_ofNat,map_sub,map_add,map_mul,map_mul,ha,mul_zero,add_zero] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by norm_num))
  refine ⟨ha,hs,p.zero ?_ q⟩
  have e := QS.ParticularAlg.Fast.Branch.Signed.quad_rule D w.x w.t w.a w.b w.s w.y f.dt f.db f.dy
  change D w.errQ = w.speedS*w.errQ+_*w.errS+_*w.errA+_*w.x at e
  simp only [e,map_add,map_mul,ha,hs,hx]
  ring

theorem landing (hx : p.φ w.x = 0) (ht : ∀ c : ℂ, p.φ (w.t-algebraMap ℂ A c) ≠ 0)
    (hy : p.φ w.y ≠ 0) (err : p.φ w.errA = 0 ∧ p.φ w.errS = 0 ∧ p.φ w.errQ = 0) :
    w.Landing D (RingHom.ker p.φ) := by
  refine ⟨RingHom.ker_isPrime _,p.stable,hx,p.c,p.l,ht,?_,err.1,err.2.1,err.2.2⟩
  rw [RingHom.mem_ker,map_mul,map_sub,map_pow,map_one]
  apply mul_ne_zero hy
  intro e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
    (show p.φ w.t ^ 2 = 1^2 by rw [one_pow]; exact (sub_eq_zero.mp e).symm) with h|h
  · exact ht 1 (by rw [map_sub,map_one,map_one,h,sub_self])
  exact ht (-1) (by rw [map_sub,map_neg,map_one,map_neg,map_one,h,sub_self])

end Trace

end
end QS.RankTransverse.V.Fast.Angle.Chart
