module

public import QS.Proofs.AlgFastBranchPoleTests
import Mathlib.Tactic.Ring

/-! Assemble P. The projective calculation and the local tests
are kept separate from residue arithmetic and the two applications
of the inhomogeneous residual equation. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open LaurentSeries MomentField Pressure

noncomputable section

variable {w : Polar} {v : Place w.k w.G}

theorem Angle.unit (f : FiniteFace w v) (g : Angle w v) (hb : v.Small w.B) :
    v.At (w.v^2) 1 := by
  have he := (g.eq.sub (hb.scale f.b)).sub (hb.scale f.t).two.two
  rw [show (w.B+2*w.v)^2-2*(1+w.v^2)-w.B*w.B-2*(2*(w.v*w.B)) = 2*(w.v^2-1) by ring] at he
  have hh := he.times (2:Germ)⁻¹ (inv_mem (ofNat_mem _ _))
  have hn : (2:Germ) ≠ 0 := by
    rw [← map_ofNat (algebraMap ℂ Germ)]
    exact (map_ne_zero_iff _ (algebraMap ℂ Germ).injective).mpr (by norm_num)
  rw [inv_mul_cancel_left₀ hn] at hh
  rwa [Place.At,map_one]

theorem Vertical.sign (g : Vertical w v w.α) :
    ∃ j : ℂ, j^2 = -1 ∧ v.At (derivative ℂ w.β/w.α^2) (2*j) := by
  let x := derivative ℂ w.β/w.α^2
  have he : v.Small (x^2+4) := by
    have hh := g.eq
    rw [div_self g.nonzero,one_pow,mul_one] at hh
    exact hh
  let i := algebraMap ℂ Germ Complex.I
  have hi : i^2 = -1 := by unfold i; rw [← map_pow,Complex.I_sq,map_neg,map_one]
  rw [show x^2+4 = (x-2*i)*(x-2* -i) by
    rw [show (x-2*i)*(x-2* -i) = x^2-4*i^2 by ring,hi]; ring] at he
  rcases he.prime with h|h
  · exact ⟨Complex.I,Complex.I_sq,by rw [Place.At,map_mul,map_ofNat]; exact h⟩
  exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by
    rw [Place.At,map_mul,map_ofNat,map_neg]; exact h⟩

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

theorem principal (h : Chart d J s) (hv : PoleBound (residual d s)) :
    Principal (polar h) := by
  intro v
  rcases principal_faces h v with ⟨f,g⟩|⟨u,f,g⟩|⟨f,g⟩|g|g|g|⟨g,ha⟩
  · by_cases ht : v.Small (1+(polar h).v^2)
    · exact g.direction f ht
    by_cases hb : v.Small (polar h).B
    · exact (g.axis f (g.unit f hb) hb).elim
    exact (g.moving f ht hb).elim
  · by_cases hx : v.Small (polar h).x
    · exact ⟨u,g.direction f hx⟩
    exact (g.tilt f hx).elim
  · rcases g with g|g
    · exact (stationary _ (-145/117) _ (.inl ⟨rfl,rfl,rfl⟩) ((g.first f).zero hv f.pole)).elim
    exact (stationary _ 0 _ (.inr ⟨rfl,rfl,rfl⟩) ((g.second f).zero hv f.pole)).elim
  · exact g.exclude.elim
  · exact g.exclude.elim
  · obtain ⟨j,hj,hs⟩ := g.sign
    by_cases hb : v.At ((polar h).β/(polar h).α) (-j)
    · exact (g.fixed j hj hs hb).elim
    exact (g.line j hj hs hb).elim
  exact (g.beta ha).elim

end

end QS.ParticularAlg.Fast.Branch
