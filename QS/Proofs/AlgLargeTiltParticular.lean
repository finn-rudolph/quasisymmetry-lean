module

public import QS.Proofs.AlgLargeTiltBoundary
public import QS.Proofs.AlgLargeTiltAxis
public import QS.Proofs.AlgLargeTiltExclusion
public import QS.Proofs.AlgLargeTiltOverlap
public import QS.Proofs.AlgIsotropicBranch

/-! Initial data for `ParticularAlgebraicity`. Both signs of H1 are excluded after the
coordinate change, without a surface hypothesis. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G}

namespace LargeTilt

def raw (w : Polar) := QS.LargeTilt.chart w.X w.p w.T w.α w.β
  (LaurentSeries.derivative ℂ w.β) (w.k^2) w.G

theorem axis (g : LargeTilt (polar h) v) : QS.LargeTilt.Axis (raw (polar h)) v := by
  refine ⟨g.p,g.t,g.a,g.b,g.s,Direction.norm_small v,g.pole,?_,?_⟩
  · change ((polar h).k^2)⁻¹ ∈ _
    rw [← inv_pow]
    exact Signed.ell_base _
  change Transcendental ℂ (((polar h).k^2)⁻¹)
  rw [← inv_pow]
  exact Signed.ell_trans _

theorem first (h : Chart d J s) (hx : (polar h).X ≠ 0) (r : QS.Isotropic.Rigid) :
    QS.LargeTilt.FirstExcluded (raw (polar h)).self := by
  intro K hK aK φ j hj hc _ e
  have hp : (polar h).p ≠ 0 := by
    intro hz
    apply e.1
    have hu : (raw (polar h)).self.u = 0 := Subtype.ext (show (polar h).p/(polar h).X = 0
      by rw [hz,zero_div])
    exact (congrArg φ hu).trans (map_zero _)
  let u : Signed (polar h) := ⟨hp,j,hj⟩
  have cg : QS.LargeTilt.Change (raw (polar h)) u.frame j := by
    refine QS.LargeTilt.Change.of_chart hx hp rfl ?_ ?_ ?_ ?_ ?_ rfl rfl ?_
    · rw [div_eq_mul_inv]; rfl
    · rw [div_eq_mul_inv]; rfl
    · rw [div_eq_mul_inv]; rfl
    · rw [div_eq_mul_inv]; rfl
    · rw [div_eq_mul_inv,← inv_pow]; rfl
    rw [← inv_pow]; rfl
  exact cg.reject φ hj hc e (u.tilted_prime r)

theorem conditional (g : LargeTilt (polar h) v)
    (ready : QS.LargeTilt.Prepared (raw (polar h))) (rigid : QS.Isotropic.Rigid)
    (origin : QS.LargeTilt.Classification) (edge : QS.LargeTilt.EdgeClassification) : False :=
  QS.LargeTilt.exclude g.axis (inv_ne_zero g.hX) ready (first h g.hX rigid) origin edge

end LargeTilt

end
end QS.ParticularAlg.Fast.Branch
