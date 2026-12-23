module

public import QS.Statements.RankOneCircle
public import QS.Statements.RankOneDisk
public import QS.Statements.TransverseKernelRigidity
public import QS.Statements.BinormalMixedRigidity
public import QS.Statements.BinormalSliceRigidity
import QS.Proofs.OneCircleBranch
import QS.Proofs.OneCircleAssembly

/-! The circle in the rank-one case (`statements/RankOneCircle.md`).

`circle_of_cover` is the explicit form for given units `c` and disk `d` of `RankOneDisk`: the
physical curve is `η l = c.d⁻¹ • ε • γ(c.d l)` with period `2πg/c.d` and curvature `c.d κ₀`,
where `κ₀` is the constant normalized curvature. `rankOneCircle_of` uses the first part of
`RankOneDisk`, `TransverseKernelRigidity`, `BinormalMixedRigidity` and the second part of
`BinormalSliceRigidity`. The proof of `ClosedFrenetCircle` identifies the physical curve. -/

public section

namespace QS.OneCircle

open RankOne

/-- **Explicit circle for the units and disk of `RankOneDisk`.** -/
theorem circle_of_cover (h13 : TransverseKernelRigidity) (h14 : BinormalMixedRigidity)
    (h15 : BinormalSliceRigidity) {U Γ : Set E3} {B : E3 → E3} {p s : E3 → ℝ} {I : Set ℝ}
    (fill : IsAngularFilling U Γ B p s I) {Φ : ℝ → E3 → E3} {K : E3 → E3} {Ψ : E3 → ℝ}
    {A a : ℝ → ℝ} {F₀ A₀ Ψ₀ ε : ℝ} (core : HasCoreData U Γ B p s I Φ K Ψ A a F₀ A₀ Ψ₀)
    (sig : HasPrimitiveSignature Γ K Ψ 1 ε) {c : DiskScale} {d : Disk}
    (cov : Covers U Γ B p Φ K Ψ F₀ A₀ Ψ₀ ε c d) (rows : d.HasRows) :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧ (∀ l, Frenet.curvature d.axis l = κ₀ ∧ Frenet.torsion d.axis l = 0) ∧
      ∃ o e : E3,
        IsAxisCircle Γ o e (c.d * κ₀)⁻¹ ∧
        IsClosedCurve (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) (d.period / c.d) ∧
        Set.range (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) = Γ ∧
        (∀ l, deriv (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) l =
          fieldTangent B (c.d⁻¹ • (ε • d.axis (c.d * l)))) ∧
        HasConstantFrenetData (fun l => c.d⁻¹ • (ε • d.axis (c.d * l))) (d.period / c.d)
          (c.d * κ₀) 0 := by
  obtain ⟨κ₀, τ₀, hκ, hconst⟩ := constantOn_of_rows h13 h14 h15 fill core sig cov rows
  obtain ⟨hτ, rest⟩ := physical_circle cov sig.sign hκ (fun l => (hconst l trivial).1)
    (fun l => (hconst l trivial).2)
  exact ⟨κ₀, hκ, fun l => ⟨(hconst l trivial).1, hτ ▸ (hconst l trivial).2⟩, rest⟩

/-- **The rank-one circle from the disk and the three rigidity results.** -/
theorem rankOneCircle_of (h12 : RankOneDisk) (h13 : TransverseKernelRigidity)
    (h14 : BinormalMixedRigidity) (h15 : BinormalSliceRigidity) : RankOneCircle := by
  intro U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ ε core sig
  obtain ⟨c, d, cov, rows⟩ := h12.1 U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ ε core sig
  obtain ⟨κ₀, -, -, o, e, hcirc, hclosed, hrange, htan, hfrenet⟩ :=
    circle_of_cover h13 h14 h15 fill core sig cov rows
  exact ⟨o, e, c.d * κ₀, _, _, hcirc, hclosed, hrange, htan, hfrenet⟩

end QS.OneCircle
