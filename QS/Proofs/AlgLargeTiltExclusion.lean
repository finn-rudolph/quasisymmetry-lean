module

public import QS.Proofs.AlgLargeTiltAxis
public import QS.Proofs.AlgLargeTiltCubic
public import QS.Proofs.AlgLargeTiltEndpoint

/-! Common large-tilt exclusion in `TransverseKernelRigidity` and `ParticularAlgebraicity`. Both
boundary arguments take place before passing to a surface. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg ParticularAlg.Fast.Branch

noncomputable section

/-- All input calculations are independent of the dimension of the
X-chart image. The first series classification gives H1 or the y-axis.
Only a nonzero d requires the second series classification. -/
theorem exclude {k G : Germ} {v : Place k G} {p : Frame Germ} (axis : Axis p v)
    (cn : p.c ≠ 0) (prepared : Prepared p) (first : FirstExcluded p.self)
    (origin : Classification) (edge : EdgeClassification) : False := by
  let _ := p.finite
  obtain ⟨χ,o⟩ := axis.origin
  obtain ⟨D,d,h,w,e,zero⟩ := prepared
  have hc : p.self.c ≠ 0 := fun h => cn (congrArg Subtype.val h)
  obtain ⟨K,hK,aK,φ,j,q⟩ := second p.generates hc e o origin first
  by_cases dn : d = 0
  · subst d
    exact zero_excluded q p.generates hc e (zero rfl)
  exact endpoint_excluded q e p.generates hc dn edge

end
end QS.LargeTilt
