module

public import QS.Statements.RankOneDisk
import QS.Lib.RankDiskChange
import QS.Lib.RankDiskRiccati

/-! The free identities of `RankOneDisk` (`statements/RankOneDisk.md`, "Free identities").
`change` is `RankDisk.change_coeff` (exact for every `m ≥ 2`, no smoothness of `f` or tilt
law). `recentered` is `RankDisk.recentered_row`: the coefficients of `before 2`
(RankDiskRecenter) moved into the differential ring `smooth J`, where the tilt law cancels the
third derivatives of `k`. -/

@[expose] public section

namespace QS.RankDisk

open QS.Pressure QS.RankOne
open scoped ContDiff

/-- The free change of the curl columns. -/
theorem change (d : RankOne.Data) (J : Set ℝ) :
    ∀ m : ℕ, 2 ≤ m → m ≤ 4 → ∀ f : ℝ → ℝ, ContDiffOn ℝ ∞ f J →
      ∀ i : ℕ, i < m → ∀ l ∈ J,
        coeff (d.residual (Data.addFree m (d.before m) f) m) (m - 1 - i) i l =
          d.initial m i l + coeff (d.increment m f) (m - 1 - i) i l :=
  fun _ hm _ f _ _ hi l _ => change_coeff hm f hi l

/-- The second column at degree two for `b = 0`. -/
theorem recentered (d : RankOne.Data) (J : Set ℝ) (hreg : d.RegularOn J) (hric : d.RiccatiOn J) :
    d.c.b = 0 → ∀ l ∈ J,
      d.row 2 1 l = 4 * deriv d.energy l +
        d.K l * (d.c.d₃ - 2 * d.s l * d.c.e + d.s l ^ 2 * d.c.j) + d.c.j / d.K l :=
  fun hb l hl => recentered_row hreg hric hb l hl

theorem freeIdentitiesOn (d : RankOne.Data) (J : Set ℝ) (hreg : d.RegularOn J)
    (hric : d.RiccatiOn J) : d.FreeIdentitiesOn J :=
  ⟨change d J, recentered d J hreg hric⟩

end QS.RankDisk
