module

public import QS.Proofs.AlgStarSection
import QS.Data.AlgStarMixed
import QS.Lib.CertSum

/-! The two mixed implications for the signed sections of `TransverseKernelRigidity` and
`ParticularAlgebraicity`. The input uses pressure and differentiated N through source order
eleven, with the order-five N and order-six pressure resonances left free before the pressure
pivot. In particular we need no equation on N₅.

Both integer identities in `QS.Data.AlgStarMixed` include the exact multiple of R₄ from
division by its A² pivot. They are checked on the supplied rows after
undoing the weighted change of d. No element of K is divided out apart
from a positive integer scale. -/

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open Cert

variable {K : Type} [Field K] {l : Slots K} {d h : K}

/-- At V = 0 the residual rows alone give the degree-fifteen product. -/
private theorem pure_product [CharZero K] (q : Constraints l d h) (hv : l.v = 0) :
    l.x ^ 8 * l.y ^ 7 = 0 := by
  refine Mixed.gives (values l d h) ?_ Mixed.zeroV_check
  intro i
  by_cases hi : Nat.blt i 24 = true
  · rw [Mixed.row, Bool.cond_true, hi, Bool.cond_true,
      Mixed.atZeroV_eval (values l d h) hv, q.rows i (Nat.blt_eq.mp hi)]
  rw [Mixed.row, Bool.cond_true, Bool.eq_false_iff.mpr hi, Bool.cond_false, eval_nil]

/-- At VXY ≠ 0, W₀ is available as an extra generator. Its multiplier
restores the h terms removed in the degree-sixteen matrix calculation. -/
private theorem pole_product [CharZero K] (q : Constraints l d h)
    (hw : eval (values l d h) wRow = 0) : l.x ^ 14 * l.y ^ 2 = 0 := by
  refine Mixed.gives (values l d h) ?_ Mixed.withPole_check
  intro i
  by_cases hi : Nat.blt i 24 = true
  · rw [Mixed.row, Bool.cond_false, hi, Bool.cond_true, q.rows i (Nat.blt_eq.mp hi)]
  rw [Mixed.row, Bool.cond_false, Bool.eq_false_iff.mpr hi, Bool.cond_false, hw]

public theorem Constraints.products {K : Type} [Field K] [Algebra ℂ K]
    {l : Slots K} {d h : K} (q : Constraints l d h) : l.Products := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  exact ⟨pure_product q, fun hv hx hy => pole_product q (q.pole hx hy hv)⟩

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
