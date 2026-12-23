module

public import QS.Lib.MomentFieldOrder
public import QS.Lib.MomentFieldDeriv
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import QS.Lib.MomentFieldPuiseuxBound
import QS.Lib.MomentFieldValuationCoords

/-!
# Newton–Puiseux at infinity with derivations

The theorem `exists_puiseux_order` gives a place at `z = ∞` of a finite extension of `k(z)`,
where `k = ℝ(i, s, t)`, with coordinate derivations `∂_s, ∂_t, ∂_z` and the chain rule for a
derivation `D` of the ambient field.
-/

@[expose] public section

namespace QS.MomentField

variable {K : Type*} [Field K] [Algebra ℝ K]

/-- `ds, dt, dz` are the coordinate derivations of `F` for the coordinates `s, t, z` (killing
`ℝ` and `i`). -/
structure IsCoordDerivs (F : IntermediateField ℝ K) (I s t z : K) (ds dt dz : K → K) : Prop where
  derivS : IsDerivOn F ds
  derivT : IsDerivOn F dt
  derivZ : IsDerivOn F dz
  ds_I : ds I = 0
  dt_I : dt I = 0
  dz_I : dz I = 0
  ds_s : ds s = 1
  ds_t : ds t = 0
  ds_z : ds z = 0
  dt_s : dt s = 0
  dt_t : dt t = 1
  dt_z : dt z = 0
  dz_s : dz s = 0
  dz_t : dz t = 0
  dz_z : dz z = 1

/-- **Newton–Puiseux at `z = ∞` with derivations.** Let `s, t, z ∈ K` be algebraically
independent over `ℝ`, `i² = -1`, and `h` algebraic over `ℝ(i, s, t, z)`; put `k = ℝ(i, s, t)` and
`F = k(z, h)`. Then there are

* the order `ord : K → ℚ` of a valuation of `K`, trivial on `k`, with `ord z = -1`: the
  Puiseux order at a place of `F` over `z = ∞` (coefficients in the algebraic closure of `k`,
  value group in `ℚ`), extended to `K` (Gauss extension over a transcendence basis of `K/F`,
  then an algebraic extension; the value group stays in `ℚ`);
* the coordinate derivations `∂_s, ∂_t, ∂_z` of `ℝ(i, s, t, z)`, extended uniquely to `F`;

such that every derivation `D` of `K` killing `ℝ` and `i` satisfies the chain rule on `F`, and
the partials do not lower the order, `∂_z` raising it by at least one (termwise differentiation
of Puiseux series: coefficients for `∂_s, ∂_t`, the exponent for `∂_z`).

The order comes from `exists_order_pole_of_algebraicIndependent`. The derivations are built along
`ℝ(i) ⊆ ℝ(i, s) ⊆ ℝ(i, s, t) ⊆ ℝ(i, s, t, z) ⊆ F` (`exists_coordDeriv`); the chain rule is
uniqueness (`chain_rule`); the bounds hold at every place over `z = ∞` trivial on `k`
(`ordGe_coordDerivs`, from `ordGe_derivOn_of_isAlgebraic`: in place of Puiseux series, a
uniformizer of `k̄(z, h)`, approximation over the residue field `k̄` and a bootstrap). -/
theorem exists_puiseux_order [CharZero K] {D : K → K} (hD : IsRealDeriv D) {I s t z h : K}
    (hI : I ^ 2 = -1) (hDI : D I = 0) (hind : AlgebraicIndependent ℝ ![s, t, z])
    (halg : IsAlgebraic (IntermediateField.adjoin ℝ {I, s, t, z}) h) :
    ∃ (ord : K → ℚ) (ds dt dz : K → K), IsOrder ord ∧
      (∀ c ∈ IntermediateField.adjoin ℝ ({I, s, t} : Set K), c ≠ 0 → ord c = 0) ∧
      ord z = -1 ∧
      IsCoordDerivs (IntermediateField.adjoin ℝ {I, s, t, z, h}) I s t z ds dt dz ∧
      (∀ f ∈ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K),
        D f = D s * ds f + D t * dt f + D z * dz f) ∧
      (∀ f ∈ IntermediateField.adjoin ℝ ({I, s, t, z, h} : Set K), f ≠ 0 →
        OrdGe ord (ds f) (ord f) ∧ OrdGe ord (dt f) (ord f) ∧ OrdGe ord (dz f) (ord f + 1)) := by
  obtain ⟨ord, ho, hk, hz⟩ := exists_order_pole_of_algebraicIndependent hI hind
  obtain ⟨ds, hds, hsI, hss, hst, hsz⟩ := exists_coordDeriv hI hind halg 1 0 0
  obtain ⟨dt, hdt, htI, hts, htt, htz⟩ := exists_coordDeriv hI hind halg 0 1 0
  obtain ⟨dz, hdz, hzI, hzs, hzt, hzz⟩ := exists_coordDeriv hI hind halg 0 0 1
  simp only [map_one, map_zero] at hss hst hsz hts htt htz hzs hzt hzz
  have hz0 : z ≠ 0 := by simpa using hind.ne_zero 2
  exact ⟨ord, ds, dt, dz, ho, hk, hz,
    ⟨hds, hdt, hdz, hsI, htI, hzI, hss, hst, hsz, hts, htt, htz, hzs, hzt, hzz⟩,
    chain_rule hD hDI halg hds hdt hdz hsI htI hzI hss hst hsz hts htt htz hzs hzt hzz,
    ordGe_coordDerivs halg ho hk hz hz0 hds hdt hdz hsI htI hzI hss hst hsz hts htt htz hzs hzt
      hzz⟩

end QS.MomentField
