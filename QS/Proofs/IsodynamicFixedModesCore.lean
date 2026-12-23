module

public import QS.Defs.IsodynamicSlabs
public import QS.Defs.IsodynamicModes
import QS.Proofs.IsoFixedNormalize
import QS.Proofs.IsoTestLemma2
import QS.Proofs.IsodynamicCentralOrbit
import QS.Proofs.IsodynamicJoinInputs
import QS.Proofs.IsodynamicJoinGlue
import QS.Proofs.ZeroJoinFixed
import Mathlib.Topology.MetricSpace.Thickening

/-! The fixed mode estimate for a reference with the data of `IsodynamicJoinInputs`. The
reduction from an arbitrary adapted reference is in IsodynamicJoinFixedModes.

* ZeroJoinFixedData, Limits, Errors and IsoFixedNormalize take limits of the six
  normalized modes y, d, u, Pd, h, P²d along a putative family of bad slabs.
* ZeroJoinFixedTransverse and IsoFixedRows apply the maximum principle to the four X
  equations. In the limit only u and h can remain.
* IsoFixedCommute and Pivot commute X with P on y and u. The first
  commutation gives the limiting pivot equation, including the term γ X u.
* IsoFixedTransport and ZeroJoinFixedSelect use stationary squared moduli to choose
  extrema on the moving meridional slices. IsoFixedCurved and Touch find
  a single zero of H with limiting β nonzero, giving u = 0 by that equation.
* IsoFixedPeriod uses the second commutation at an extremum of the
  imaginary part of (A X u / b²)ₙ times the conjugate mode of h. The cost
  of controlling the resulting error product gives exponent 3/2 up to losses.

The pressure increment below only uses first-order geometry on the join.
No assumption on the transverse order or the pitch is needed. -/

public section

namespace QS.IsoFixedModes

open Set Metric Meridian
open Meridian.High (terms)
open Meridian.High (Join)

variable {A₀ : ℝ}
open scoped ContDiff

variable {d : IsoJoin} {α : ℝ → ℝ} {U : Set E3} {c : ℝ}

private noncomputable def increment (j : Join A₀) (L D : ℝ) (z : E3) :=
  Join.Lam j z - L + 2 * D * (j.f.ψ z - j.c)

private theorem smooth_increment (j : Join A₀) (L D : ℝ) :
    ContDiffOn ℝ ∞ (increment j L D) j.U :=
  ((Join.inv_Lam (b := j)).smooth.sub contDiffOn_const).add
    (contDiffOn_const.mul (j.reg.smooth.sub contDiffOn_const))

private theorem diff_increment {j : Join A₀} {z : E3} (hz : z ∈ j.U)
    (L D : ℝ) (W : E3 → E3) :
    along W (increment j L D) z =
      along W (Join.Lam j) z + 2 * D * along W j.f.ψ z := by
  have h := ((j.reg.diff (Join.inv_Lam (b := j)).smooth hz).hasFDerivAt.sub_const L).add
    (((j.reg.diff j.reg.smooth hz).hasFDerivAt.sub_const j.c).const_mul (2 * D))
  change HasFDerivAt (increment j L D) _ z at h
  rw [along, h.fderiv, add_apply, smul_apply, smul_eq_mul]
  rfl

private theorem normal_increment {j : Join A₀} {z : E3} (hz : z ∈ j.S)
    (L D : ℝ) (hd : along j.f.X j.p z = D) :
    along j.f.X (increment j L D) z = 0 ↔ (terms j.f).β z = 0 := by
  have hu := j.inside hz
  have h : along j.f.X (increment j L D) z =
      (2 * j.f.ℓ z * j.f.b z ^ 2) * (terms j.f).β z := by
    rw [diff_increment hu, show along j.f.X j.f.ψ z = 1 from j.reg.X_flux hu,
      ← hd, Join.pressure_X hz]
    ring
  have he := j.reg.ell_pos hu
  have hb := j.reg.b_pos hu
  rw [h, mul_eq_zero, or_iff_right (by positivity : 2 * j.f.ℓ z * j.f.b z ^ 2 ≠ 0)]

private theorem tangent_increment {j : Join A₀} {z : E3} (hz : z ∈ j.U)
    (L D : ℝ) (ht : along j.f.T (increment j L D) z = 0) : (terms j.f).H z = 0 := by
  rw [diff_increment hz, show along j.f.T j.f.ψ z = 0 from j.reg.T_flux hz,
    mul_zero, add_zero, Join.T_Lam hz] at ht
  have hb := j.reg.b_pos hz
  have h₀ := (mul_eq_zero.mp ht).resolve_left (by positivity)
  change j.f.ρ z * (j.f.g z - j.f.η z * j.f.t z) = 0
  rw [h₀, mul_zero]

private theorem lam_const (j : Join A₀) (hi : HasConstantStrength j.S j.B)
    {x : E3} (hx : x ∈ j.S) (y : E3) (hy : y ∈ j.S) :
    Join.Lam j y = ‖j.B x‖ ^ 2 := by
  rw [← Join.star_sq (j.inside hy), real_inner_self_eq_norm_sq, ← Join.field hy, hi y hy x hx]

/-- The fixed mode estimate with no restriction on transverse order. -/
theorem core (ok : d.Valid) (hA : d.A d.t₀ ≠ 0) (hc : d.Center c) (ha : d.Adapted α U)
    (hin : ∃ r₀ > 0, ∀ r ∈ Set.Ioc 0 r₀, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → d.Inputs α U c r σ) :
    ∃ r₀ > 0, ∀ r ∈ Set.Ioc 0 r₀, ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ n : ℤ, n ≠ 0 →
      ∀ τ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc 0 ε₀,
        ∀ x ∈ d.slab c r σ ε,
          let F := d.amplitude c r σ ε
          d.modeSize α x n ≤ if F = 0 then 0 else C * F ^ ((3 : ℝ) / 2 - τ) := by
  obtain ⟨r₀,hr₀,hall⟩ := hin
  obtain ⟨Y,hY⟩ := ok.leaves.chart
  have hx : Y 0 ∈ d.S := by rw [IsoJoin.S, ← hY.range_eq]; exact ⟨0,rfl⟩
  have hp : α c ≠ 0 := by
    rw [← hc _ hx, ha.actual _ (ha.inside hx), hx.2]
    exact hA
  refine ⟨r₀,hr₀,?_⟩
  intro r hr σ hσ n hn τ hτ
  have input := hall r hr σ hσ
  have H := IsoJoin.inputs_ref ok.toCore ha input
  let j := ok.toCore.join (IsoZeroJoin.central_orbit ok) (JoinInputs.speed_ne_zero ok)
    hc ha input.jets rfl
  obtain ⟨D,hD⟩ := Join.pressure_X_const j
  let L := ‖d.B (Y 0)‖ ^ 2
  have hL : ∀ y ∈ j.S, Join.Lam j y = L := lam_const j ok.leaves.constant hx
  have hS := IsoJoin.compact ok.toCore
  have he : ∀ z ∈ cthickening r d.S, j.f.ψ z = c → z ∈ j.S :=
    fun _ hz h => Meridian.mem_of_level H.slabs.reach hS.isClosed hz h
  let contact : Fixed.Contact j.f (cthickening r d.S) U c := {
    pairing := hp
    iso := fun z hz h => Join.H_zero hL (he z hz h)
    G := increment j L D
    smooth_G := smooth_increment j L D
    level_G := fun z hz h => by
      rw [increment, hL z (he z hz h), show j.f.ψ z = j.c from h, sub_self, sub_self,
        mul_zero, add_zero]
    normal_G := fun z hz h => normal_increment (he z hz h) L D (hD z (he z hz h))
    touch := fun _ hz => tangent_increment (j := j) hz L D }
  let b := j.setting.fixed_family (kind := .nonzero) j.adapted contact H hr.1 hσ n hn
  exact ⟨5, by norm_num, b.five τ hτ⟩

end QS.IsoFixedModes
