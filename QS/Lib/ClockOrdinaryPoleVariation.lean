module

public import QS.Lib.ClockOrdinaryPoleModes
public import QS.Lib.ClockOrdinaryPoleArithmetic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Riccati and the oscillator equations in the common fractional
window. There is no nonintegral variation of the phase coefficients. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

variable {u : Curve} {v : Place} {r X a b y : ℂ}

theorem Gap.ric {U : ℂ} (f : Gap u v) (hx : f.Has (u.x/u.k) X a) (hp : f.Has (u.P/u.k) r b)
    (hy : f.Has (u.Y/u.k) U y) :
    r*(1-(f.order:ℂ))*a + b*X = 2*X*a := by
  have hn := u.nk
  have hd := nP u
  have hh := hp.mul (hx.add (hx.D (div_mem u.state.2.2.2.1 u.state.1)))
  have hs := f.phase.mul f.phase
  have he := ((hx.mul hx).add ((f.const (u.n^2)).mul hs)).add
    (((f.const (-u.n^2)).mul (hs.mul hs)).mul hs)
  have he' := he.add (((f.const (2*u.n)).mul hy).mul (hs.mul f.phase))
  have ee : u.P/u.k * (u.x/u.k + derivative ℂ (u.x/u.k) / u.P) =
      u.x/u.k*(u.x/u.k) + c (u.n^2)*(q u*q u) +
        c (-u.n^2)*(q u*q u*(q u*q u))*(q u*q u) + c (2*u.n)*(u.Y/u.k)*(q u*q u*q u) := by
    rw [div_eq_mul_inv u.x,derivative_mul,derivative_inv hn,k_D,u.Dx,q,K,
      map_mul,map_ofNat,map_neg,map_pow]
    field_simp
    ring
  rw [ee] at hh
  simp only [add_zero,mul_zero,zero_mul,zero_add] at hh he'
  have hbase : r*X = X*X := Near.eq hh.1 he'.1
  rw [hbase] at hh
  have hu := hh.unique he'
  rw [Gap.speed] at hu
  linear_combination hu

def NoVariation (u : Curve) (v : Place) (X r U : ℂ) (d : ℕ) :=
  ∀ (f : Gap u v) (_ : f.m < d) (a b y : ℂ) (z : ℕ → ℂ),
    f.Has (u.x/u.k) X a → f.Has (u.P/u.k) r b → f.Has (u.Y/u.k) U y →
    (∀ i, 19 ≤ i → i < 25 → f.Has (jetVars u.d u.s i) (z i) 0) →
    a = 0 ∧ b = 0 ∧ y = 0

structure Approx (h : OrdinaryPole u v) (X r U : ℂ) (m : ℕ) where
  x : Polynomial ℂ
  p : Polynomial ℂ
  y : Polynomial ℂ
  modes : ℕ → Polynomial ℂ
  hx : Fits h m (u.x/u.k) x
  hp : Fits h m (u.P/u.k) p
  hy : Fits h m (u.Y/u.k) y
  hm : ∀ i, 19 ≤ i → i < 25 → Fits h m (jetVars u.d u.s i) (modes i)
  x₀ : x.coeff 0 = X
  p₀ : p.coeff 0 = r
  y₀ : y.coeff 0 = U

theorem approximate {U : ℂ} {d : ℕ} (h : OrdinaryPole u v) (hx : Near v (u.x/u.k) X)
    (hp : Near v (u.P/u.k) r) (hy : Near v (u.Y/u.k) U) (hr : r ≠ 0)
    (hk : NoVariation u v X r U d) : Nonempty (Approx h X r U d) := by
  obtain ⟨a,ha,ha₀,ha₁,ha₂⟩ := initial_values h hx hp hy
  have kill (f : Gap u v) (hf : f.m < d) (b : Ix → ℂ) (hh : ∀ i, f.Has (vec u i) (a i) (b i)) :
      ∀ i, b i = 0 := by
    have hh₀ := hh (.inl 0)
    have hh₁ := hh (.inl 1)
    have hh₂ := hh (.inl 2)
    rw [ha₀] at hh₀
    rw [ha₁] at hh₁
    rw [ha₂] at hh₂
    have hm := mode_zero f hr hh₁ hh
    have hm' (i : ℕ) (hi : 19 ≤ i) (hj : i < 25) :
        f.Has (jetVars u.d u.s i) (a (pick i)) 0 := by
      have hh' := hh (pick i)
      have hz : b (pick i) = 0 := hm _ _
      rw [pick_eq u i hi hj,← hz]
      exact hh'
    obtain ⟨h₁,h₂,h₃⟩ := hk f hf _ _ _ (fun i => a (pick i)) hh₀ hh₁ hh₂ hm'
    rintro (i|⟨i,j⟩)
    · fin_cases i
      · exact h₁
      · exact h₂
      exact h₃
    exact hm i j
  obtain ⟨p,hp',_⟩ := lift h (vec_mem u) ha kill d le_rfl
  refine ⟨⟨_,_,_,fun i => p (pick i),hp' (.inl 0),hp' (.inl 1),hp' (.inl 2),?_,
    (hp' (.inl 0)).lead hx,(hp' (.inl 1)).lead hp,(hp' (.inl 2)).lead hy⟩⟩
  intro i hi hj
  rw [pick_eq u i hi hj]
  exact hp' _

end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
