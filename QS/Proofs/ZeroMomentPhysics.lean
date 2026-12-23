module

public import QS.Proofs.ZeroMomentCore
import QS.Proofs.ZeroMomentBracketFlat
import QS.Proofs.ZeroMomentTrace
import QS.Proofs.MomentAssembly

/-! The physical moment equations at a zero primitive Hessian. The main lemmas are
`bracket_second_order` (in the `ZeroMomentBracket` modules), `trace_core` (in the
`ZeroMomentTrace` modules), `first_moment` and `second_moment` (in `MomentAssembly`).

All take the full hypotheses of `ZeroHessianMoments` (`Setting`); those about one
parametrization also take a one-turn magnetic parametrization `η` of the core (`IsAxisParam`)
and the core value `lam` of `λ = (curl B)·B/|B|²` (constant on `Γ`, proved in
`Setting.exists_current`). Notation along `η`:
`k` the curvature, `w = k²`, `x = k'/k`, `y = τ - lam/2` (`wf`, `xf`, `yf`), `T = B/|B|`,
`V = T × D_T T` (`= kL` on `Γ`), `W = N/k` (`normalField` spatially), `ν = 1/w`.

* `trace_core`: on `Γ`, `4E' = Vλ` along `η` for `E = x² + y² + w/4`, proved
  (`trace_identity`, `ZeroMomentTrace`). With `β = D_B B = ∇(F/2 + p)` and `ζ = ⟨β, B⟩ = BF/2`
  (cubic by `PrimitiveRanks`), the frame sum of `D²ζ = 0` on `Γ` gives
  `d(tr (DB)² + |DB|²)(B) = 6k²x + Vλ`; on `Γ`, `tr (DB)² + |DB|² = 4E + 3w` and `w' = 2k²x`.
* `bracket_second_order`: `[T, V] = O₂`, proved (`Setting.bracket_flat`,
  `ZeroMomentBracketFlat`). From it `ZeroMomentSecondOrder` proves `T(Vλ) = O₂`, and
  `ZeroMomentCurrents` proves `first_transport` (`T(V(Vλ)) = 0`) and `second_transport`
  (`T(Z(Vλ)) = 0`) with the brackets `[B, V] = 0` and `[B, W] = -2B + (2y/w)V` on `Γ`.
* (`exists_quartic` is proved in `ZeroMomentQuartic` from the two jet lemmas of
  `ZeroMomentJets`.)
* `first_moment`, `second_moment`: the equations proved in `MomentAssembly`
  (`first_moment_assembled`, `second_moment_assembled`). These combine the quartic forcing,
  the transverse rows and the identity `d(Σ_u D²ζ(u, u)) = dΩ - d(Vλ) - 3k⟨N, ·⟩Vλ`, with
  `Vλ = 0` at `η l` from `trace_identity` and constant energy. -/

public section

namespace QS.ZeroMoment

open scoped ContDiff

variable {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ} {Φ : ℝ → E3 → E3}
  {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {A₀ Ψ₀ σ : ℝ}

/-- On the core, `4E' = Vλ`. In `trace_identity`, the second derivative of the cubic
`⟨D_B B, B⟩ = BF/2` vanishes on `Γ`; its trace over the Frenet frame is `4E' - Vλ`, by
`D_B B = ∇(F/2 + p)`, `div B = 0` and the frame matrix of `DB`. -/
theorem trace_core (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    (l : ℝ) :
    4 * deriv (fun l => Moments.r (xf η) (yf η lam) l + wf η l / 4) l =
      Moments.Vlambda B (η l) :=
  trace_identity H hη hlam l

/-- `[T, V] = O₂`: the first derivative of the bracket `[T, V] = DV·T - DT·V` vanishes on the
core. Its value there is zero (`bracket_tangent`). This follows from the identity
`[T, V] = T × ∇ξ + ξ (T × ∇f) + T × (Dρ·T) - DT (T × ρ)` on `U` (`f = log |B|`, `ξ = Tf`,
`ρ = D_T T - ∇f = ∇p/|B|² - ξT`, `bracket_eq`), whose terms are flat to second order on `Γ`
because `PrimitiveRanks` makes `ξ` and `ρ` cubic (`Setting.bracket_flat`). No transverse frame
expansion. -/
theorem bracket_second_order (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) :
    ∀ x ∈ Γ, fderiv ℝ (fun z => fderiv ℝ (Moments.V B) z (fieldTangent B z) -
      fderiv ℝ (fieldTangent B) z (Moments.V B z)) x = 0 :=
  fun _ hx => H.bracket_flat hx

/-- First moment. `4(VE)' = V²λ + VΔξ`, `VE = -2S'`. In `first_moment_assembled` we use the frame
`(T, N, L)` at `η l`, the quartic forcing
`d(Σ_u D²ζ(u, u))(V) = -8w(p₁ + 2p₂m + p₃(m² + w⁻²))`, `dΩ(V) = -8S''` and
`d(Σ_u D²ζ(u, u))(V) = dΩ(V) - V(Vλ)` (the `Vλ` term vanishes). `hm` is not used. -/
theorem first_moment (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {m : ℝ → ℝ} (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l)
    {a₄ b₄ c₄ d₄ e₄ : ℝ} (hQ : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄) (l : ℝ) :
    deriv (deriv (Moments.S E (xf η) (yf η lam))) l =
      wf η l * (3 / A₀ * c₄ + 2 * (3 / A₀ * d₄) * m l +
        3 / A₀ * e₄ * (m l ^ 2 + (wf η l)⁻¹ ^ 2)) -
      fderiv ℝ (Moments.Vlambda B) (η l) (Moments.V B (η l)) / 8 :=
  first_moment_assembled H hη hlam hE hQ l

/-- Second moment. `4(ZE)' = ZVλ + ZΔξ`, `ZE = WE - mVE`. The proof of `second_moment_assembled` uses
the same three identities along `Z = W - mV`, `dΩ(Z) = -8𝒯'`, and `Vλ = 0` at `η l` (`4E' = Vλ`,
`E` constant). -/
theorem second_moment (H : Setting U Γ B p s I Φ K Ψ A a A₀ Ψ₀ σ) {η : ℝ → E3} {P : ℝ}
    (hη : IsAxisParam Γ B η P) {lam : ℝ} (hlam : ∀ x ∈ Γ, parallelCurrentCoeff B x = lam)
    {γ : ℝ} (hγ : ∀ x ∈ Γ, fderiv ℝ (parallelCurrentCoeff B) x (normalField B x) = γ)
    {E : ℝ} (hE : ∀ l, Moments.r (xf η) (yf η lam) l = E - wf η l / 4)
    {m : ℝ → ℝ} (hm : ∀ l, HasDerivAt m (2 * yf η lam l / wf η l) l)
    {a₄ b₄ c₄ d₄ e₄ : ℝ} (hQ : Moments.HasQuartic Ψ η m a₄ b₄ c₄ d₄ e₄) (l : ℝ) :
    deriv (Moments.T E (2 * E ^ 2 - lam ^ 2 * E / 2) lam (lam - γ / 2) (wf η) (xf η)
        (yf η lam) m) l =
      wf η l * (3 / A₀ * b₄ + 2 * (3 / A₀ * c₄) * m l +
        3 / A₀ * d₄ * (m l ^ 2 + (wf η l)⁻¹ ^ 2)) -
      fderiv ℝ (Moments.Vlambda B) (η l) (Moments.W η l - m l • Moments.V B (η l)) / 8 :=
  second_moment_assembled H hη hlam hγ hE hm hQ l

end QS.ZeroMoment
