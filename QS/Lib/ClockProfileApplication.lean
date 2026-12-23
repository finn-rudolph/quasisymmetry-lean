module

public import QS.Lib.ClockProfileCheck

/-! Interface to the two Sylvester projections. The polynomials are in
D' = dD and W with coefficients in the integral quadratic order. -/

@[expose] public section

namespace QS.ClockProfile
open ClockCurve.Curve.Mixed

namespace Kind

/-- In each specialization the constant vector coordinate is unchanged, so there is no exception
for the two roots of factor. -/
def Projection (s : Kind) : Prop :=
  ∀ [IsDomain s.O] (φ : s.O →+* ℂ), Function.Injective φ →
    s.factor.Monic → s.factor.natDegree = 2 →
    (∀ m : Minor, (s.minor m).natDegree ≤ m.height ∧
      (∀ i, ((s.minor m).coeff i).natDegree ≤ m.total - i) ∧
      s.factor ∣ (s.minor m).coeff m.height) →
    ∀ D W : ℂ, (∀ m : Minor,
      (s.minor m).eval₂ (Polynomial.eval₂RingHom φ D) W = 0) → False

theorem exclude {s : Kind} (hc : s.Checked) (hs : s.Projection) {z : ℂ}
    (hz : s.Root z) (x : Point) (h : Jet.Eight (hz.input x) x.R) : False := by
  letI : IsDomain s.O := hz.domain
  exact hs hz.emb hz.injective s.monic s.factor_degree hc.bounds
    (s.d*x.D) x.W (hc.zero h)

theorem fast_exclusion (hc : fast.Checked) (hs : fast.Projection)
    {g D W E F R c : ℂ} (hg : ClockCurve.Curve.fastEq g = 0)
    (h : Jet.Eight (Jet.fast g D W E F c) R) : False := by
  apply exclude hc hs (fast_root hg) ⟨D,W,E,F,R,c⟩
  rw [fast_input]
  exact h

theorem linear_exclusion (hc : linear.Checked) (hs : linear.Projection)
    {g D W E F R c : ℂ} (hg : ClockCurve.Curve.linearEq g = 0)
    (h : Jet.Eight (Jet.linear g D W E F c) R) : False := by
  apply exclude hc hs (linear_root hg) ⟨D,W,E,F,R,c⟩
  rw [linear_input]
  exact h

end Kind
end QS.ClockProfile
