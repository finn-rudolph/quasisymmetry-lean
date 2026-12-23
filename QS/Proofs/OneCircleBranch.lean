module

public import QS.Defs.PhysicalRankOneRows
public import QS.Statements.TransverseKernelRigidity
public import QS.Statements.BinormalMixedRigidity
public import QS.Statements.BinormalSliceRigidity

/-! Constant normalized curvature and torsion from the equations of `RankOneDisk`
(`statements/RankOneCircle.md`).

The alternatives `InV ∨ InL` in `HasRows` and the value of `e` determine which result applies.

* V uses `TransverseKernelRigidity` on the whole line with period `2πg` and the six rows
  `R₂₀, R₃₂, R₃₀, R₄₃, R₄₂, R₄₀`.
* L with `e ≠ 0` uses `BinormalMixedRigidity` on `J = ℝ` with the lower rows and `R₄₂, R₄₃`.
* L with `e = 0` uses the second part of `BinormalSliceRigidity` on the actual filling. -/

public section

namespace QS.OneCircle

open RankOne

variable {d : Disk}

theorem lowerRowsOn (rows : d.HasRows) : d.data.LowerRowsOn Set.univ := fun l _ =>
  ⟨rows.rows 2 le_rfl (by norm_num) 0 (by norm_num) l,
    rows.rows 2 le_rfl (by norm_num) 1 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 0 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 1 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 2 (by norm_num) l⟩

theorem transverseRowsOn (rows : d.HasRows) : d.data.TransverseRowsOn Set.univ := fun l _ =>
  ⟨rows.rows 2 le_rfl (by norm_num) 0 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 2 (by norm_num) l,
    rows.rows 3 (by norm_num) (by norm_num) 0 (by norm_num) l,
    rows.rows 4 (by norm_num) le_rfl 3 (by norm_num) l,
    rows.rows 4 (by norm_num) le_rfl 2 (by norm_num) l,
    rows.rows 4 (by norm_num) le_rfl 0 (by norm_num) l⟩

theorem mixedRowsOn (rows : d.HasRows) : d.data.MixedRowsOn Set.univ :=
  ⟨lowerRowsOn rows, fun l _ =>
    ⟨rows.rows 4 (by norm_num) le_rfl 2 (by norm_num) l,
      rows.rows 4 (by norm_num) le_rfl 3 (by norm_num) l⟩⟩

/-- **Branch V,** by `TransverseKernelRigidity`. -/
theorem constantOn_of_V (h13 : TransverseKernelRigidity) (rows : d.HasRows)
    (hv : d.data.c.InV) : d.data.ConstantOn Set.univ :=
  h13 d.data d.period hv rows.regular rows.periodic rows.riccati (transverseRowsOn rows)

/-- **Branch L with `e ≠ 0`,** by `BinormalMixedRigidity` on the whole line. -/
theorem constantOn_of_mixed (h14 : BinormalMixedRigidity) (rows : d.HasRows)
    (hl : d.data.c.InL) (he : d.data.c.e ≠ 0) : d.data.ConstantOn Set.univ :=
  h14 d.data Set.univ Set.univ_nonempty isPreconnected_univ hl he rows.regular rows.riccati
    (mixedRowsOn rows)

/-- **All three branches.** Only the second part of `BinormalSliceRigidity` is used. -/
theorem constantOn_of_rows (h13 : TransverseKernelRigidity) (h14 : BinormalMixedRigidity)
    (h15 : BinormalSliceRigidity) {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (sig : HasPrimitiveSignature Γ K Ψ 1 ε) {c : DiskScale}
    (cov : Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) (rows : d.HasRows) :
    d.data.ConstantOn Set.univ := by
  rcases rows.branch with hv | hl
  · exact constantOn_of_V h13 rows hv
  · by_cases he : d.data.c.e = 0
    · exact h15.2 U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ ε core sig c d cov rows hl he
    · exact constantOn_of_mixed h14 rows hl he

end QS.OneCircle
