module

public import QS.Proofs.AngularHOneVScale
public import QS.Proofs.AngularHOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Reconstruction of the corrected V normal rows in `TransverseKernelRigidity`. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle

open Normal Projective AngularHOne

noncomputable section

open QS.ParticularAlg.Fast.Branch.Signed in
theorem mapSpin {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (p : QS.AngularHOne.Frame A) (D : Derivation ℂ A A) (r : Profile) (σ : A →ₐ[ℂ] B) :
    σ (p.angular D r) = 24*σ (D p.s) + sForm (σ p.x) (σ p.t) (σ p.a) (σ p.b)
      (σ p.s) (σ p.y) (algebraMap ℂ B r.d) (σ (D p.a)) := by
  simp only [AngularHOne.Frame.angular,sForm,map_mul,map_add,map_pow,map_one,map_ofNat,
    map_sub,AlgHom.commutes]

theorem remOf {A : Type} [CommRing A] [Algebra ℂ A]
    (w : Chart A) (D : Derivation ℂ A A) :
    (⟨w.x,w.t,w.a,w.b,w.s,w.y,w.c,w.l⟩ : QS.AngularHOne.Frame A).rem D = w.remainder D := rfl

namespace Signed

variable [CharZero LField] {z : Jet LField} (u : Signed z)

theorem spinValue (h : Path z) : u.i*(u.frame.angular (u.D h) u.params).val = c z^3*sRaw z := by
  change u.i*u.R.val (u.frame.angular (u.D h) u.params) = _
  rw [mapSpin u.frame (u.D h) u.params u.R.val]
  rw [show u.R.val (u.D h u.frame.s) = δ z u.s from rfl,
    show u.R.val (u.D h u.frame.a) = δ z (a z) from rfl,
    show u.R.val u.frame.x = x z from rfl,show u.R.val u.frame.t = u.t from rfl,
    show u.R.val u.frame.b = u.b from rfl,show u.R.val u.frame.a = a z from rfl,
    show u.R.val u.frame.s = u.s from rfl,show u.R.val u.frame.y = y z from rfl,
    show algebraMap ℂ LField u.params.d = Tilt.d z by
      change algebraMap ℂ LField (2-(z.c.e:ℂ)) = _
      rw [map_sub,map_ofNat,← QS.PressurePlace.mapR]; rfl]
  exact u.s_eq h

theorem spinComparison (h : Path z) :
    u.frame.Compare (u.frame.angular (u.D h) u.params)
      (sca u.frame (u.D h) u.J u.I u.P) (sla u.frame u.J u.I u.B) := by
  have E := u.band h (Normal.spin h.toCorrect)
  rw [h.C,mul_zero] at E
  let v := (u.strict h (Normal.c_low z)).mem0
  refine ⟨-u.J*⟨_,v⟩,-u.J*⟨_,E⟩,Subtype.ext ?_⟩
  change _ = c z*(sca u.frame (u.D h) u.J u.I u.P).val +
    l z*y z*(sla u.frame u.J u.I u.B).val + c z*c z*(-u.i*(c z^1*cQuot z)) +
    c z*y z*(-u.i*(c z^2*l z^1*(0+z.G*(sTop z-sLow z-cQuot z)-z.K*sK z-cThree z)))
  rw [← (u.recover (u.frame.angular (u.D h) u.params).val).1,u.spinValue h,u.sca_val h,u.sla_val,sRaw]
  have hi : l z*y z*z.G = 1 := by rw [← ginv h.toCorrect,inv_mul_cancel₀ h.spin]
  have hk : l z*y z*z.K = y z := by rw [← ginv h.toCorrect,y,div_eq_inv_mul]
  linear_combination u.i*c z^3*((sTop z-sLow z-cQuot z)*hi-sK z*hk)

-- Align the full regular pressure row with its homogeneous components.
set_option maxHeartbeats 600000 in
theorem magComparison (h : Path z) :
    u.frame.Compare (-(u.poleValue h+u.frame.rem (u.D h)+u.shift h*u.frame.y))
      (mca u.frame (u.D h) u.J u.I u.P) (mla u.frame (u.D h) u.J u.I u.B) := by
  have E := (u.strict h (Normal.magnetic h.toCorrect)).mem0
  rw [h.M,mul_zero] at E
  let v := (u.strict h (Normal.m_low z)).mem0
  refine ⟨⟨_,v⟩,⟨_,E⟩,Subtype.ext ?_⟩
  rw [show u.frame.rem (u.D h) = _ from remOf u.chart (u.D h)]
  change -(W z+(u.chart.remainder (u.D h)).val+(u.shift h).val*y z) =
    c z*(mca u.frame (u.D h) u.J u.I u.P).val +
    u.frame.l.val*y z*(mla u.frame (u.D h) u.J u.I u.B).val + c z*c z*(c z^2*mQ z) +
    c z*y z*(c z^3*(0-z.G*z.r*(M.six z+M.five z)-M.four z-M.cross z-
      z.K*(M.pi z*z.X^3+M.two z z.X z.p 1)-z.G*mQuot z-mFour z))
  rw [mul_right_comm u.frame.l.val (y z),u.mca_val h,u.mla_val h,
    W,u.remainder h,u.shift_val h,xc,mQuot]
  have cancel : z.G*z.r*y z = 1 := by
    rw [y,show z.G*z.r*(z.K/z.G) = z.K*z.r*(z.G/z.G) by ring,h.unit,div_self h.spin,one_mul]
  linear_combination c z^4*(M.six z+M.five z+mQ z)*cancel

theorem poleRate (h : Path z) :
    u.frame.proj (u.D h (u.poleValue h)) =
    u.frame.proj ((4-2*u.frame.a-4*u.frame.L-u.frame.x)*u.poleValue h) := by
  let R : u.R := -u.frame.x^2*(3*⟨_,u.pi_mem⟩*u.frame.y*(2*(-u.J*u.frame.t)-u.frame.l*u.frame.c))
  apply u.frame.pressureRate (u.D h) (R := R)
  apply Subtype.ext
  change δ z (W z) = (4-2*a z-4*u.L-x z)*W z -
    c z*c z*(-x z^2*(3*M.pi z*y z*(2*(-u.i*u.t)-l z*c z)))
  rw [u.dW h]; ring

end Signed

theorem fromV {A : Type} [CommRing A] [Algebra ℂ A]
    {p : QS.AngularHOne.Frame A} {D : Derivation ℂ A A} {r : Profile}
    {J I B P W : A} (e k t : A) (he : e = 2-algebraMap ℂ A r.d)
    (link : Matches J I B r)
    (flow : p.Flow D)
    (dx : p.proj (D p.x) = p.proj ((p.x-p.L)*p.x-2*p.z r))
    (q : p.Compare (p.radial D r) (4*J*p.l*(p.b-3*p.t)) (-4*p.x*(I^2-J*p.t*B)))
    (s : p.Compare (p.angular D r) (sca p D J I P) (sla p J I B))
    (dw : p.proj (D W) = p.proj ((4-2*p.a-4*p.L-p.x)*W))
    (m : p.Compare (-(W+p.rem D+
      (M.shift e p.x 1 (-(p.t^2)) p.L (p.t*(p.b-p.a*p.t)) (p.H D-p.t*p.N) +
        (p.x^2*(9*e^2-15*e-36*k+12)+p.x*(18*e-24)+72*t*p.c^2)*(p.y*(1-p.t^2)))*p.y))
        (mca p D J I P) (mla p D J I B)) :
    p.Laws D r W := by
  have g := flow.core (d := algebraMap ℂ A r.d) q.zero s.zero
  refine ⟨⟨flow.dt,flow.db,flow.dy,flow.dc,flow.dl,dx,radialLaw link q,spinLaw g link s⟩,dw,?_⟩
  have a := magLaw g link m
  rw [← he]
  unfold M.shift at a
  unfold AngularHOne.Frame.shift
  have v := p.square
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,map_pow,map_neg] at a v ⊢
  linear_combination a -
    ((p.proj p.x)^2*(9*(p.proj e)^2-15*p.proj e-36*p.proj k+12)+
    p.proj p.x*(18*p.proj e-24)+72*p.proj t*(p.proj p.c)^2)*v

theorem Signed.laws [CharZero LField] {z : Jet LField} (u : Signed z) (h : Path z) :
    u.frame.Laws (u.D h) u.params (u.poleValue h) := by
  have he : u.data z.c.e = 2-algebraMap ℂ u.R u.params.d := by
    apply Subtype.ext
    change algebraMap ℂ LField (z.c.e:ℂ) = 2-algebraMap ℂ LField (2-(z.c.e:ℂ))
    rw [map_sub,map_ofNat,sub_sub_cancel]
  exact fromV (P := u.P) (u.data z.c.e) (u.data (z.c.higher 2 2)) (u.data (z.c.higher 4 0))
    he u.matchesProfile (u.axes h) (u.move h) (u.radial h) (u.spinComparison h)
    (u.poleRate h) (u.magComparison h)

end
end QS.RankTransverse.V.Fast.Angle
