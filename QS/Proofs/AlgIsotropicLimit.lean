module

public import QS.Proofs.AlgIsotropicBranch
import QS.Proofs.AlgIsotropicPlace
import Mathlib.Tactic.Ring

/-! The finite place of `ParticularAlgebraicity` in the signed chart. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

private theorem double_spin {w : Polar} {v : Place w.k w.G} {u : Signed w}
    (g : Isotropic v u) : v.Small (2*w.S-u.J*(w.x*(1+w.a)+4*w.a-4*w.a^2-8)) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  rw [show 2*w.S-u.J*(w.x*(1+w.a)+4*w.a-4*w.a^2-8) =
      2*(w.S-u.J*(w.x*(1+w.a)/2+2*w.a-2*w.a^2-4)) by ring]
  exact g.s.two

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {v : Place (polar h).k (polar h).G} {u : Signed (polar h)}

theorem Isotropic.limit (g : Isotropic v u) (f : FiniteFace (polar h) v)
    (r : QS.Isotropic.Rigid) : v.Small (polar h).x := by
  let w := polar h
  have ang : v.Small (w.v+u.J) := by
    have e := g.t
    rw [Place.At,map_neg,sub_neg_eq_add] at e
    exact e
  have hl : w.ell ∈ base w.k :=
    pow_mem (inv_mem (IntermediateField.subset_adjoin ℂ _ (Set.mem_singleton _))) 2
  exact QS.Isotropic.finite_iso (v := v) (T := w.v) (B := w.B) (S := w.S)
    u.generatesFrame u.horizon.val (fun _ => u.tilted_prime r)
    ((base w.k).algebraMap_mem u.j) u.sign rfl rfl rfl f.x f.t f.a f.b f.s
    (Direction.norm_small v) f.pole (v.bounded hl) ang g.b g.conic (double_spin g)

end
end QS.ParticularAlg.Fast.Branch
