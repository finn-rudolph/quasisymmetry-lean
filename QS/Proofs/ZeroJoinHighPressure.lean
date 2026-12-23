module

public import QS.Proofs.ZeroJoinHighTrack

/-! The pressure slope in flux is tangentially constant at the join.
The identity along the full reference direction is used before taking
one normal derivative. The rotational derivative of pressure vanishes
on the joining torus because pressure is constant there. -/

@[expose] public section
namespace QS.Meridian.High.Point

open Set
open scoped ContDiff
noncomputable section

variable (b : Point 0)

theorem Rpressure : ContDiffOn ℝ ∞ (along b.f.R b.join.p) b.U :=
  b.reg.smooth_along b.f.smooth_R.contDiffOn b.smooth_p

theorem prT : b.T b.pressure + b.pitch*b.ofFun b.Rpressure = 0 := by
  let hd := b.j.domain
  have hr : b.Rel (b.speed*(b.T b.pressure + b.pitch*b.ofFun b.Rpressure))
      (along b.f.star b.join.p) := by
    refine (b.rs.mul ((b.rel b.smooth_p).T.add (b.rp.mul (b.rel b.Rpressure)))).congr
      (b.reg.smooth_along b.reg.smooth_star b.smooth_p) ?_
    intro x _
    simp only [Pi.mul_apply,Pi.add_apply,along,star,P,map_smul,map_add,smul_eq_mul]
  have he := b.force b.reg.smooth_star hr
  rw [sub_self] at he
  exact (mul_eq_zero.mp he).resolve_left b.speed_ne

namespace View

variable {b} {K : Type} [Field K] (v : b.View K)

theorem rp_zero : v.p (b.ofFun b.Rpressure) = 0 := by
  refine v.on_zero (b.rel b.Rpressure) fun x hx => ?_
  exact R_invariant b.reg.unit (b.reg.diff b.smooth_p (b.join.inside hx)) fun φ =>
    b.join.setting.band.label.pressure _ b.join.setting.mem _ (b.join.rotates _ hx φ) x hx

theorem pressure_T : v.p (b.T b.pressure) = 0 := by
  obtain ⟨d,h⟩ := b.pressureT
  rw [h,v.p.map_mul,v.A,zero_mul]

theorem pressure_TX : v.T (v.X b.pressure) = 0 := by
  have h := congrArg (fun x => v.p (b.X x)) b.prT
  change v.p (b.X (_ + _)) = v.p (b.X 0) at h
  rw [map_add,v.p.map_add,map_zero,v.p.map_zero] at h
  have he : v.p b.pitch = 0 := by rw [b.pitch_eq,v.p.map_mul,v.A,zero_mul]
  change v.X (b.T b.pressure) + v.X (b.pitch*b.ofFun b.Rpressure) = 0 at h
  rwa [v.xt,v.xp,v.map b.pressure,v.pressure_T,v.rp_zero,he,mul_zero,mul_zero,zero_mul,
    add_zero,add_zero,add_zero] at h

theorem pressure_force :
    v.X b.pressure = v.p b.speed*(v.p b.ell*v.p b.k*v.p b.speed-v.X b.speed) := by
  obtain ⟨d,h⟩ := b.pressureX
  simp only [X,h,v.p.map_add,v.p.map_mul,v.p.map_sub,v.A,zero_mul,add_zero]

end View
end
end QS.Meridian.High.Point
