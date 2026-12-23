module

public import QS.Proofs.ZeroJoinHighFrame
public import QS.Proofs.ZeroJoinHighRescale
import Mathlib.Tactic.Ring

/-! From the meridional equations to the algebraic system. The errors drop out via the order-two
estimate on all of their derivatives. -/

@[expose] public section

namespace QS.Meridian.High

open Set
open scoped ContDiff

variable {f : Meridian} {U : Set E3} {v : E3 → E3} {H : E3 → ℝ} {x : E3}

namespace Source

variable (h : f.Regular U) (hv : ContDiffOn ℝ ∞ v U)
include h hv

theorem Py (hx : x ∈ U) :
    along f.P (f.y v) x =
      (((terms f).β*f.d v + (terms f).γ*f.u v + (terms f).α*f.y v) + f.errY v H) x := by
  have hl : f.A x * f.ℓ x * f.ρ x = f.L x := by
    rw [h.ell_eq hx,L]
    have hb := (h.b_pos hx).ne'
    have hr := (h.rho_pos hx).ne'
    field_simp
  rw [h.Py H hv hx,TL h hx]
  simp only [terms,Data.γ,Pi.mul_apply,Pi.neg_apply,Pi.sub_apply,Pi.add_apply,y]
  rw [← hl]
  ring

theorem Pu (hx : x ∈ U) :
    along f.P (f.u v) x =
      ((terms f).B*along f.R (f.y v) + ((terms f).pd*f.d v + (terms f).pu*f.u v +
        (terms f).py*f.y v) + f.errU v H) x := by
  rw [h.Pu H hv hx]
  simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.pow_apply,Pi.inv_apply,Pi.add_apply,
    Pi.ofNat_apply,y,η,div_eq_mul_inv]
  ring

theorem Xy (hx : x ∈ U) :
    along f.X (f.y v) x =
      ((terms f).c*along f.P (f.d v) + ((terms f).δ*H + (terms f).jd*f.d v +
        (terms f).ju*f.u v + (terms f).jy*f.y v) + f.errX v H) x := by
  rw [h.Xy H hv hx]
  simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.add_apply,y]
  ring

theorem Xd (hx : x ∈ U) (hd : divergence v x = 0) :
    along f.X (f.d v) x =
      ((terms f).f*along f.R (f.u v) + ((terms f).ld*f.d v + (terms f).lu*f.u v +
        (terms f).ly*f.y v) + f.errD v H) x := by
  rw [h.Xd H hv hx hd]
  simp only [terms,Pi.mul_apply,Pi.neg_apply,Pi.add_apply,Pi.one_apply,y,Meridian.Q]
  ring

end Source

/-- Four scalar tests on the reference at a point of the join. The first
two just exclude curvature flat to all orders. -/
structure Tests (f : Meridian) (x : E3) : Prop where
  J : Visible f x (terms f).J
  Δ : Visible f x (terms f).Δ
  quad : Visible f x ((terms f).quad (along f.T))
  obs : Visible f x ((terms f).obs (along f.T))

theorem Plane.Pair.detect {b : Plane} {g : Data b.Q} (h : b.Pair g (terms b.f))
    (t : b.meter.Parameter) (hf : Tests b.f b.z) : g.Detect t.scale b.T := by
  have hr := (b.reg.rho_pos b.center).ne'
  have he := (b.reg.ell_pos b.center).ne'
  refine ⟨h.B.good_val t ?_,h.Δ.good t hf.Δ,h.J.good t hf.J,h.I.good_val t ?_,
    h.quad.good t hf.quad,h.obs.good t hf.obs⟩
  · simp [terms,hr]
  · simp [Data.I,terms,hr,he]

namespace Sample

variable (s : Sample) (m : Modes s.b) {g : Data s.b.Q} {w : s.b.Q}

theorem initial (h : s.b.Pair g (terms s.b.f)) (hw : s.b.Coeff w s.b.f.pitch)
    (hd : ∀ z ∈ s.b.U, divergence s.v z = 0)
    {Y D U H : s.b.Q} (hy : m.Image Y (s.b.f.y s.v)) (hD : m.Image D (s.b.f.d s.v))
    (hu : m.Image U (s.b.f.u s.v)) (hH : m.Image H s.H) :
    Initial (h.frame hw m.t) Y D U H := by
  have a := invariants s.b.reg
  have b := s.data.forcing
  have hv := s.data.smooth_v
  have hγ := (a.A.mul a.H).mul a.c
  refine ⟨?_,?_,?_,?_,?_,h.ta⟩
  · have hh := (((hD.mul h.β a.β.eq).add (hu.mul h.γ hγ.eq)).add (hy.mul h.α a.α.eq)).add
      (s.error m b.Py)
    rw [add_zero] at hh
    exact (hy.P hw).eq hh (fun _ hx => Source.Py s.b.reg hv hx)
  · have hh := ((hy.R.mul h.B a.B.eq).add
      (((hD.mul h.pd a.pd.eq).add (hu.mul h.pu a.pu.eq)).add (hy.mul h.py a.py.eq))).add
      (s.error m b.Tu)
    rw [add_zero] at hh
    exact (hu.P hw).eq hh (fun _ hx => Source.Pu s.b.reg hv hx)
  · have hh := (((hD.P hw).mul h.c a.c.eq).add
      ((((hH.mul h.δ a.δ.eq).add (hD.mul h.jd a.jd.eq)).add
        (hu.mul h.ju a.ju.eq)).add (hy.mul h.jy a.jy.eq))).add (s.error m b.Xa)
    rw [add_zero] at hh
    exact hy.X.eq hh (fun _ hx => Source.Xy s.b.reg hv hx)
  · have hh := ((hu.R.mul h.f a.f₀.eq).add
      (((hD.mul h.ld a.ld.eq).add (hu.mul h.lu a.lu.eq)).add (hy.mul h.ly a.ly.eq))).add
      (s.error m b.Xd)
    rw [add_zero] at hh
    exact hD.X.eq hh (fun _ hx => Source.Xd s.b.reg hv hx (hd _ hx))
  · exact (hH.P hw).eq (s.error m b.PH) (fun _ hx => s.b.reg.PH s.H hx)

/-- Simultaneous control of all three normalized scalar modes along any
moving point with subpower frequencies tending to infinity. -/
theorem vanishing (hd : ∀ z ∈ s.b.U, divergence s.v z = 0) (hf : Tests s.b.f s.b.z) :
    s.b.b.Tiny (s.values m.n (s.b.f.y s.v)) ∧
    s.b.b.Tiny (s.values m.n (s.b.f.d s.v)) ∧
    s.b.b.Tiny (s.values m.n (s.b.f.u s.v)) := by
  obtain ⟨g,hg⟩ := s.b.lift_terms
  obtain ⟨w,hw⟩ := Plane.coefficient (b := s.b) s.b.reg.smooth_omega
  obtain ⟨Y,hy⟩ := s.image m s.data.unknowns.y
  obtain ⟨D,hD⟩ := s.image m s.data.unknowns.d
  obtain ⟨U,hu⟩ := s.image m s.data.unknowns.u
  obtain ⟨H,hH⟩ := s.image m s.data.unknowns.defect
  obtain ⟨rfl,rfl,rfl⟩ := (s.initial m hg hw hd hy hD hu hH).zero (hg.detect m.t hf)
  exact ⟨hy.rep.tiny,hD.rep.tiny,hu.rep.tiny⟩

end Sample
end QS.Meridian.High
