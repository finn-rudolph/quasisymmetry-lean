module

public import QS.Defs.AngularAction
public import QS.Defs.RotationJets
public import QS.Proofs.ZeroJoinSlab

/-! Common setting for `ZeroPairingJoin` and the two isodynamic joins (`FiniteOrderFrontier`).
The speed is nonzero even when the pairing vanishes. The reference profile,
slabs and error estimates are constructed by `JoinSetting.meridian_inputs`.

* `ZeroJoinMean` compares the actual action to the reference rotation.
* `ZeroJoinFixed` builds the common fixed-frequency family. At zero pairing it also proves the
  Cartesian estimate. At nonzero pairing `IsodynamicFixedModesCore` supplies the extra
  geometry.
* `ZeroJoinHigh` uses four visibility tests on `Meridian.High.Join A₀`,
  where `A₀` records the pairing on the central level.
* `ZeroJoinLocal` sums the estimates and passes to a collar.

Notation: `S = S_{t₀}` is the joining leaf, `R = R_{o,e}`, `v = K - R`, `c` the value of `Ψ`
on `S`, `ψ = orbitMean o e Ψ`, and
`D_ε = joinSlab S o e Ψ c r τ ε = {x ∈ cthickening r S : 0 ≤ τ(ψ(x) - c) ≤ ε}` for a side
`τ = ±1`. `M` is any componentwise bound of `v` on `D_ε`, so `F_ε = sup_{D_ε} |v|` is at most
`√3 M`. The mode `azimuthalMode o e v x i n` is the `i`-th Cartesian component of the `n`-th
Fourier coefficient in the rotating frame at `x`; in the rotation-invariant frame `(T, N, R)`
it is a bounded combination of the modes of `a, d, u` (and `a = y - L u`).

Each lemma is stated unconditionally. If `F_ε = 0` for some `ε`, every mode vanishes on the
smaller slabs. Otherwise `F_ε > 0` for every `ε` (the slabs increase). Each lemma holds for
every small collar radius `r`: for `ε` small the slabs of two radii coincide, since `D_ε`
shrinks to `S` as `ε → 0` (`ψ - Ψ` is flat on `S` and `dΨ ≠ 0` there because `a(t₀) ≠ 0`). -/

public section

namespace QS

open Set Metric

/-- The hypotheses of `ZeroPairingJoin` at one joining leaf, with nonzero speed, at any pairing. -/
structure JoinSetting (V : Set E3) (B : E3 → E3) (p s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (A a : ℝ → ℝ) (o e : E3) (t₀ : ℝ) :
    Prop where
  band : IsRegularBand V B p s I
  action : IsRegularAngularAction V B s I Φ K Ψ A a
  unit : ‖e‖ = 1
  mem : t₀ ∈ I
  speed : a t₀ ≠ 0
  flat : MatchesRotationToAllOrders (leaf V s t₀) K o e

/-- The action primitive is constant on the central leaf. -/
theorem JoinSetting.center {V : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ} {A a : ℝ → ℝ} {o e : E3} {t₀ : ℝ}
    (h : JoinSetting V B p s I Φ K Ψ A a o e t₀) :
    ∃ c, ∀ x ∈ leaf V s t₀, Ψ x = c := by
  obtain ⟨ψr, -, -, hψr⟩ := h.action.radial
  exact ⟨ψr t₀, fun x hx => by rw [hψr x hx.1, hx.2]⟩

end QS
