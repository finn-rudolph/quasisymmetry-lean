module

public import QS.Proofs.TransverseAlgPolar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Take the residue of the two parts of C that can survive division by K p X². Combine the two
real coefficients using the conic sign before applying the residue contradictions. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section



namespace Equal

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {z : Jet F} {v : QS.MixedArc.Place F} {J : F} {H : ℝ} {m : ℚ}
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {h : Thin v z J H m} {E : R → R} {ψ : regular h.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ E}

open Joint

def high (y t w u a g R₀ R₁ S₂ : R) :=
  -8*y*t*R₀ + 6*t*R₁ - 2*R₀*u - 2*g*a - S₂ +
    (2*y^2*t + 2*y*w*t + y*u/2 - a/4)

def mid (y t w u g R₀ S₀ S₁ i b d : R) :=
  3*w*b/2 - u/4 - 3*u*i/2 - 7*u*g/2 - 11*y*t/2 +
    2*y*t*i - 2*y*t*g + 5*b/2 + 2*y*t^2*b +
    3*t*d/4 - 5*t*i/2 - 5*t*g/2 - 5*t*R₀ - 5*S₀/2 - 5*S₁/2

namespace Point

variable (s : Point h σ) {l : R} (p : Image σ (area z/(z.K*z.p)) (s.t*l))
include s p

set_option maxHeartbeats 800000 in -- clear the three normalizing factors
theorem principal : Image σ (leading z/(z.K*z.p*z.X^2))
    (high s.y s.t s.w (s.t*s.w) (s.t*(E s.w+(s.w+1)*s.w)) (s.r-1/4) ((1-s.y)/4)
      (E ((1-s.y)/4)+(2*s.y-1)*((1-s.y)/4)) (s.t*accel E s.y s.w l)) := by
  have a := (((Image.num σ 8).neg.mul s.py).mul s.pt).mul s.radial
  have b := a.add (((Image.num σ 6).mul s.pt).mul s.radialD)
  have c := (b.sub (((Image.num σ 2).mul s.radial).mul s.dt)).sub
    (((Image.num σ 2).mul s.pg).mul s.ddt)
  have e := (((Image.num σ 2).mul s.py.sq).mul s.pt).add
    ((((Image.num σ 2).mul s.py).mul s.pw).mul s.pt)
  refine ((c.sub (s.turnD p)).add ((e.add ((s.py.mul s.dt).frac 2)).sub
    (s.ddt.frac 4))).replace ?_ rfl
  unfold leading
  field_simp [h.pair.pole.ne,h.k.ne,h.pole.ne]

set_option maxHeartbeats 1200000 in -- collect the signed terms linear in X
theorem other : Image σ (middleC z/(z.K*z.p*z.X^2))
    (mid s.y s.t s.w (s.t*s.w) (s.r-1/4) ((1-s.y)/4) (s.t*l) (s.t*rate E s.y s.w l)
      ((algebraMap ℝ R z.c.I)^2/s.k) (algebraMap ℝ R z.c.j/s.k) s.d) := by
  have i := (Image.real σ z.c.I).sq.div s.pk h.k
  have b := (Image.real σ z.c.j).div s.pk h.k
  have a := ((((Image.num σ 3).mul s.pw).mul b).frac 2).sub (s.dt.frac 4)
  have c := (a.sub ((((Image.num σ 3).mul s.dt).mul i).frac 2)).sub
    ((((Image.num σ 7).mul s.dt).mul s.pg).frac 2)
  have f := c.sub ((((Image.num σ 11).mul s.py).mul s.pt).frac 2)
  have q := ((Image.num σ 2).mul s.py).mul s.pt
  have g := ((f.add (q.mul i)).sub (q.mul s.pg)).add (((Image.num σ 5).mul b).frac 2)
  have j := (g.add ((((Image.num σ 2).mul s.py).mul s.pt.sq).mul b)).add
    ((((Image.num σ 3).mul s.pt).mul s.pd).frac 4)
  have k := (Image.num σ 5).mul s.pt
  have e := ((j.sub ((k.mul i).frac 2)).sub ((k.mul s.pg).frac 2)).sub (k.mul s.radial)
  refine ((e.sub (((Image.num σ 5).mul p).frac 2)).sub
    (((Image.num σ 5).mul (s.turn p)).frac 2)).replace ?_ rfl
  unfold middleC Tilt.d
  field_simp [h.pair.pole.ne,h.k.ne,h.pole.ne]
  ring

set_option maxHeartbeats 800000 in -- regroup b = (I² + j₀ t)/k
theorem residual : row E s.y s.r s.w l s.b s.d = 0 := by
  have t := (s.principal p).add (s.other p)
  rw [← add_div] at t
  have e := t.vanish h.ceiling
  have n : s.t ≠ 0 := by
    intro z0
    have a := s.tt
    rw [z0] at a
    norm_num at a
  apply mul_left_cancel₀ n
  have rb : s.b = (algebraMap ℝ R z.c.I)^2/s.k + (algebraMap ℝ R z.c.j/s.k)*s.t := by
    rw [b]
    ring
  rw [rb]
  simp only [row,high,mid,accel,rate] at e ⊢
  linear_combination e - (algebraMap ℝ R z.c.j/s.k)*(3*s.w+5)/2*s.tt

omit p in
theorem excludes : False := by
  obtain ⟨l,q,t⟩ := s.rotation
  have c : E s.d = 0 := by rw [d,σ.hd.sub,σ.hd.ofNat,σ.hd.const,sub_zero]
  exact Balance.excludes ⟨σ.hd,s.rn,s.gn,c,s.db,s.dr,s.dy,s.polar q,s.q,
    s.moving,t,s.residual q⟩

end Point

theorem Thin.excludes (s : Thin v z J H m) : False := by
  obtain ⟨S,iS,aS,φ,surj,ker⟩ := Specialize.exists_field s.germ
  let _ : CharZero S := charZero_of_injective_algebraMap (algebraMap ℝ S).injective
  obtain ⟨D,r⟩ := Specialize.lift_deriv φ surj ker
  obtain ⟨t⟩ := s.point r
  exact t.excludes

end Equal

end

end QS.RankTransverse.V
