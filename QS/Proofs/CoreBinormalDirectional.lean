module

public import QS.Proofs.CoreBinormalCross
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import QS.Proofs.CoreVariationLaplace
import QS.Proofs.CoreVariationSecond
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Vanishing of the scalar jet and the absolute value of a component read by a scan. -/

public section
namespace QS.CoreBinormal

open scoped ContDiff Topology
open Filter Set QS.CoreVariation
variable {x o e : E3} {W Γ : Set E3} {X Y B K : E3 → E3} {p Ψ f : E3 → ℝ}
    {m d : ℕ} {P : Scan x} {r c : ℝ}

theorem scalar_zero_jet (hS : Setting W B K p) (hΓ : IsAxisCircle Γ o e r)
    (hΓW : Γ ⊆ W) (hc : 0 < c) (fr : ∀ x ∈ Γ, IsKernelFrame B K p Ψ o e r c x)
    (hx : x ∈ Γ) (hn : P.Reads (jetNorm (d+3) (varU B K o e) (varV B o e)) 0) :
    P.Jet W (d+4) (varu B K p o e) ∧
    ∀ l : List E3, l.length = d+4 → P.sym (varu B K p o e) l = 0 := by
  obtain ⟨C, -, hC⟩ := scalar_estimate hS hΓ hΓW hc fr d
  have hb (l : List (Fin 3)) (hl : l.length = d+4) :
      P.Bounded (pds l (varu B K p o e)) := by
    apply Scan.Reads.bd (a := 0)
    refine hn.of_le (C := C) ?_
    filter_upwards [hC.filter_mono (nhds_le_nhdsSet hx)] with y hy
    rw [abs_of_nonneg (jetNorm_nonneg _)]
    exact hy l hl
  have hs := hS.varu_smooth o e
  refine ⟨⟨hΓW hx, hS.isOpen, hs, ?_, ?_⟩, scalar_vanish hS (hΓW hx) hΓ hx (fr x hx) hc hn hb⟩
  · intro l hl
    exact Scan.order_ds_zero (hΓW hx) hS.isOpen (hS.varU_smooth o e)
      (hS.varV_smooth o e) (hS.varu_order o e) hn (by omega)
  · intro l hl
    exact Scan.bounded_ds (hΓW hx) hS.isOpen hs l fun j hj => hb j (hj.trans hl)

theorem Scan.Reads.abs (h : P.Reads (fun y => |f y|) 1) (h0 : P.Reads f 0) : False :=
  one_ne_zero (h.unique h0.abs_zero)

end QS.CoreBinormal
