module

public import QS.Proofs.JoinCarlemanBounds
import QS.Proofs.JoinCarlemanAbsorb
import QS.Proofs.JoinCarlemanPhase
import QS.Proofs.JoinCarlemanLocal
/-! Local continuation for the normalized system with arbitrary smooth G.
Only pointwise tangency to the label at the joining point is used. -/

public section

noncomputable section

namespace QS.JoinCarleman

open Filter Topology
open scoped ContDiff


variable {W : Set E3} {o : E3} {B U G : Field} {r : Scalar}

/-- The known side has negative labels, and the centre has label zero. -/
theorem System.one_sided (S : System W B U G) (ho : o ∈ W)
    (hdiv : ∀ x ∈ W, divergence B x = 0) (hr : ContDiffOn ℝ ∞ r W)
    (h₀ : r o = 0) (hBr : fderiv ℝ r o (B o) = 0)
    (hT : along (binormal B G) r o ≠ 0) (hv : Vanishes r o U) :
    ∀ᶠ x in 𝓝 o, U x = 0 := by
  obtain ⟨C, hC, hb⟩ := S.bounds ho
  have hL : ContDiffOn ℝ ∞ (binormal B G) W := contDiffOn_cross S.hB S.hG
  have hu : Vanishes r o (proj U G) := by
    filter_upwards [hv] with x hx h
    simp [proj, hx h]
  obtain ⟨A, hA, ha⟩ := reduce_to_elliptic S.op ho S.hB hdiv hL hr
    (jet_smooth S.op S.hU) (jet_zero S.op ho hr hv) hC hb (neg_ne_zero.mpr hT)
    (along B (along B (basePhase o r)) o)
  obtain ⟨φ, hφ, hφo, hn, hd, hm, he⟩ := phase_exists S.op ho S.hB hr S.proj_smooth hu
    h₀ hBr hT hA
  apply localize S.op ho S.hU hφ hφo hn
  apply (ha φ hφ hd hm he).mono
  exact Eventually.of_forall fun p _ =>
    mul_le_mul_of_nonneg_left (mass_le (jet U) p.2 none) (by positivity)

/-- Both orientations for an arbitrary coefficient vector G. Neither a
nonvanishing assumption on B nor a neighbourhood identity Br = 0 is needed. -/
theorem System.continuation (S : System W B U G) (ho : o ∈ W)
    (hdiv : ∀ x ∈ W, divergence B x = 0) (hr : ContDiffOn ℝ ∞ r W)
    (hBr : fderiv ℝ r o (B o) = 0) (hT : fderiv ℝ r o (cross (B o) (G o)) ≠ 0)
    (hside : (∀ᶠ x in 𝓝 o, r x < r o → U x = 0) ∨ (∀ᶠ x in 𝓝 o, r o < r x → U x = 0)) :
    ∀ᶠ x in 𝓝 o, U x = 0 := by
  have hd := diff S.op hr ho
  rcases hside with h|h
  · apply S.one_sided (r := fun x => r x - r o) ho hdiv (hr.sub contDiffOn_const)
    · exact sub_self _
    · simpa [fderiv_fun_sub hd (differentiableAt_const _)] using hBr
    · simpa [along, binormal, fderiv_fun_sub hd (differentiableAt_const _)] using hT
    · exact h.mono fun _ hx hy => hx (sub_neg.mp hy)
  · apply S.one_sided (r := fun x => r o - r x) ho hdiv (contDiffOn_const.sub hr)
    · exact sub_self _
    · simp [fderiv_fun_sub (differentiableAt_const _) hd, hBr]
    · simp [along, binormal, fderiv_fun_sub (differentiableAt_const _) hd, hT]
    · exact h.mono fun _ hx hy => hx (sub_neg.mp hy)

end QS.JoinCarleman
