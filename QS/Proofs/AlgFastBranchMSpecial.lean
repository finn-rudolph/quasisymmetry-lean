module

public import QS.Proofs.AlgFastBranchMPole
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The third row on the two boundary strata. Only the first
radial derivative of Q₂ is needed in addition to the rows themselves.
The identities are written in arbitrary coefficient rings. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed

open Pressure

noncomputable section

variable {A : Type} [CommRing A]

def dQ (x t a b s y d a' d' : A) :=
  let L := a-b*t
  let l := a'-((s-L*b)*t+b*(b*(t^2-1)))
  let x' := (x-L)*x
  let y' := 2*(1-x-a)*y
  8*l*a+8*L*a'+16*(a'*a+a*a')-16*a'-4*x'*(a+1)-4*x*a'+
    y'*(2*L-6*x+d*x^2)+y*(2*l-6*x'+d'*x^2+d*(x'*x+x*x'))

def mValue (x t a b s y a' a'' s' : A) :=
  let L := a-b*t
  let b' := s-L*b
  let l := a'-(b'*t+b*(b*(t^2-1)))
  let H := a'+L*a+a^2+b^2
  let N := s+2*a*b
  let R := a''+l*a+L*a'+2*a*a'+2*b*b'+(3*L+b*t)*H+b*N
  let O := s'+2*a'*b+2*a*b'+(3*L+b*t)*N+b*H
  six x t a b H N R O+y*four t a b y H

def mAxis (t a b s y : A) :=
  let P := 2*(32*a^3+4*a^2*y-8*a^2-4*a*b*t*y+88*a*b*t-6*a*t^2*y-
    128*a*t^2+2*a*y-8*b^2-14*b*t*y-208*b*t+2*s*t*y+56*s*t+112*t^2+y^2+48*y+176)
  let Q := 12*b-4*s-3*t*y-64*t
  let T := -(4*b*t+y+16)
  P*(4*a+y)+Q*(16*s-((4*y-32)*b-t*(y^2+16*y)))+
    T*(16*(b-2*t)^2-((3*y^2+16*y+32)*t^2-2*(y+4)^2))

def mTilt (x a b s : A) :=
  let P := -16*a^2+34*a*x-24*a-45*x^2+78*x-120
  let Q := 2*(8*a^2*x-4*a^2+16*a*b*x-8*a*b+7*a*x^2+48*a*x-144*a-4*b^2+7*b*x^2+
    2*b*x-8*b+x^2-50*x+32)
  let T := 8*(-(s+2*b)+2*a^2+5*a+b*x+5*b-3*x-16)
  P*((4+x)*a+x)+Q*(b-(2+a))+T*(s+2*b-2*a*(1-a))

structure Identities (x t a b s y d a' a'' s' d' : A) : Prop where
  q : 8*a' + qForm x t a b y d = 0
  spin : 24*s' + sForm x t a b s y d a' = 0
  diff : 8*a'' + dQ x t a b s y d a' d' = 0

-- Collect the third jet polynomial and all three multiplier products at once.
set_option maxHeartbeats 600000 in
theorem Identities.axis {t a b s y d a' a'' s' d' : A}
    (h : Identities 0 t a b s y d a' a'' s' d') :
    4*mValue 0 t a b s y a' a'' s' = 3*mAxis t a b s y := by
  obtain ⟨q,g,r⟩ := h
  dsimp only [qForm,sForm,dQ,mValue,mAxis,six,four] at q g r ⊢
  linear_combination 24*a*r-8*b*g+
    6*(8*a^2-12*a*b*t-2*a*y-40*a+4*a'+4*b^2+48*b*t+3*t^2*y-124*t^2-3*y+20)*q

-- Same polynomial comparison on the tilt stratum t=1, Y=0.
set_option maxHeartbeats 600000 in
theorem Identities.tilt {x a b s d a' a'' s' d' : A}
    (h : Identities x 1 a b s 0 d a' a'' s' d') :
    2*mValue x 1 a b s 0 a' a'' s' = 12*mTilt x a b s := by
  obtain ⟨q,g,r⟩ := h
  dsimp only [qForm,sForm,dQ,mValue,mTilt,six,four] at q g r ⊢
  linear_combination 12*a*r-4*b*g+
    (24*a^2-36*a*b+30*a*x-120*a+12*a'+12*b^2+144*b-45*x^2-2*x-312)*q

variable [Algebra ℂ A] {w : Polar} {u : Signed w} (f : u.Regular) (π : u.horizon →ₐ[ℂ] A)

theorem map_remainder : π f.remainder =
    mValue (π u.x₀) (π u.t₀) (π u.a₀) (π u.b₀) (π u.s₀) (π u.y₀)
      (π (f.δ u.a₀)) (π (f.δ (f.δ u.a₀))) (π (f.δ u.s₀)) := by
  have hH : f.δ f.H = f.δ (f.δ u.a₀) +
      (f.δ u.a₀-((u.s₀-u.rate₀*u.b₀)*u.t₀+u.b₀*(u.b₀*(u.t₀^2-1))))*u.a₀ +
      u.rate₀*f.δ u.a₀+2*u.a₀*f.δ u.a₀+2*u.b₀*(u.s₀-u.rate₀*u.b₀) := by
    simp only [Regular.H,pow_two,rate₀,map_add,sub_diff,f.δ.leibniz,smul_eq_mul,f.dt,f.db]
    ring
  have hN : f.δ (Regular.N u) = f.δ u.s₀ + 2*f.δ u.a₀*u.b₀ + 2*u.a₀*(u.s₀-u.rate₀*u.b₀) := by
    simp only [Regular.N,map_add,f.δ.leibniz,smul_eq_mul,f.db,show f.δ 2 = 0 from f.δ.map_natCast 2]
    ring
  unfold Regular.remainder Regular.R Regular.O
  rw [hH,hN]
  simp only [six,four,mValue,Regular.H,Regular.N,rate₀,map_mul,map_add,sub_image,neg_image,
    map_pow,map_ofNat,map_one]

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : Chart d J s}
  {u : Signed (polar h)} (f : u.Regular) (π : u.horizon →ₐ[ℂ] A)

theorem section_rows (hc : π u.c₀ = 0) (hl : π u.ℓ = 0) :
    ∃ D E : A, Identities (π u.x₀) (π u.t₀) (π u.a₀) (π u.b₀) (π u.s₀) (π u.y₀)
      D (π (f.δ u.a₀)) (π (f.δ (f.δ u.a₀))) (π (f.δ u.s₀)) E := by
  obtain ⟨D,i,j,k,l,ha,hs⟩ := restrictions f
  refine ⟨π D,π (f.δ D),?_,?_,?_⟩
  · have he := congrArg π ha
    simpa only [qForm,map_add,sub_image,map_mul,map_pow,map_one,map_ofNat,hc,hl,zero_mul,
      add_zero] using he
  · have he := congrArg π hs
    simpa only [sForm,map_add,sub_image,neg_image,map_mul,map_pow,map_one,map_ofNat,hc,hl,
      zero_mul,add_zero] using he
  have he := congrArg π (congrArg f.δ ha)
  have hx : π (f.δ u.x₀) = (π u.x₀-π u.rate₀)*π u.x₀ := by
    simp only [f.dx,xRate,sub_image,neg_image,map_mul,map_add,map_pow,hc]
    ring
  simp only [qForm,pow_two,sub_diff,map_add,f.δ.leibniz,smul_eq_mul,
    show f.δ 2 = 0 from f.δ.map_natCast 2,show f.δ 4 = 0 from f.δ.map_natCast 4,
    show f.δ 6 = 0 from f.δ.map_natCast 6,show f.δ 8 = 0 from f.δ.map_natCast 8,
    show f.δ 16 = 0 from f.δ.map_natCast 16,f.δ.map_one_eq_zero,f.dc,f.dl,f.dy,f.dt,f.db,
    sub_image,neg_image,map_mul,map_ofNat,map_one,map_zero,hx,hc,hl] at he
  simp only [rate₀,sub_image,map_mul] at he
  unfold dQ
  linear_combination he

/-- On a stable section with xY = 0, a scalar multiple of the
reduced pressure polynomial inherits the rate of the pole. -/
theorem scaled_pressure (hc : π u.c₀ = 0) (hl : π u.ℓ = 0)
    (hz : π u.x₀ * π u.y₀ = 0) (hs : ∀ z, π z = 0 → π (f.δ z) = 0)
    (z : u.horizon) (n m : ℕ) (he : (n:A) * π f.remainder = (m:A) * π z) :
    (m:A) * (π (f.δ z) - π (4-2*u.a₀-4*u.rate₀-u.x₀)*π z) = 0 := by
  obtain ⟨W,i,j,k,l,hw,hd⟩ := f.pressure (constants d s) (m_row h)
  have he' : (n:A) * π W + (m:A) * π z = 0 := by
    rw [hw]
    simp only [map_add,map_mul,neg_image,hc,hl,hz,zero_mul,add_zero]
    linear_combination -he
  have h₀ := hs (n*W+m*z) (by rw [map_add,map_mul,map_mul,map_natCast,map_natCast]; exact he')
  simp only [map_add,f.δ.leibniz,f.δ.map_natCast,smul_zero,add_zero,smul_eq_mul,
    hd,map_mul,map_natCast,hc,map_zero,zero_mul] at h₀
  linear_combination h₀ - π (4-2*u.a₀-4*u.rate₀-u.x₀)*he'

end

end QS.ParticularAlg.Fast.Branch.Signed
