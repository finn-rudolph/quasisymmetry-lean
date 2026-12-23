module

public import QS.Lib.ParticularAlgFace
public import QS.Lib.ParticularAlgSample
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries

noncomputable section

open EndPoint Joint Tilt Speed

variable {R : Type} [CommRing R] [Algebra ℂ R] {A : Subalgebra ℂ Germ}
  {V : ValuationSubring Germ} {k p T j n x i b pp d f H : Germ}
  {q : Collapse A V (relative p) R}
variable {K U G J B S Y : R}


def cross2 (p T : Germ) := p*D (D T)-T*D (D p)
def cross3 (p T : Germ) := p*D (D (D T))-T*D (D (D p))
def rate (D : Derivation ℂ R R) (B Y : R) := D B - Y*B - B^2

structure Point (k n x p T j : Germ) (q : Collapse A V (relative p) R)
    (K U G J B Y : R) : Prop where
  base : ∀ a ∈ alg k, a ∈ A
  sign : Sign j
  pn : p ≠ 0
  curvature : Image q k K
  inv : Image q k⁻¹ U
  norm : Image q (Tilt.norm p T) G
  imag : Image q j J
  y : Image q (k^2/(4*Tilt.norm p T)) Y
  beta : Image q (rotation p T j) B
  small : Image q p⁻¹ 0
  u : Image q (x*p⁻¹) 0
  polar : Image q (T*p⁻¹) (-J)
  n : n ∈ A

variable (o : Point k n x p T j q K U G J B Y)
  (r : Forced k n x p T i b pp d f H)

include o

theorem Point.sq : J^2 = -1 :=
  (o.imag.pow 2).transfer (Image.one q).neg o.sign.sq

theorem Point.imagD : q.δ J = 0 :=
  o.imag.diff.transfer (Image.zero q) (by rw [relative_apply,o.sign.fixed.D,zero_div])

include r in
theorem Point.spin : Marked q p 1 (Joint.spin p T) (J*G*B) := by
  rw [Marked,pow_one]
  have h := (o.imag.mul o.norm).mul o.beta
  have hn := r.hg
  have he : j*Tilt.norm p T*rotation p T j = Joint.spin p T*p⁻¹ := by
    unfold rotation
    rw [← mul_div_assoc,div_eq_iff hn]
    linear_combination (-Tilt.norm p T*(Joint.spin p T*p⁻¹))*o.sign.sq
  rwa [← he]

include r

theorem Point.gUnit : IsUnit G := o.norm.unit r.hg (o.base _ (inv_mem r.hG))

theorem Point.yUnit : IsUnit Y := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  exact o.y.unit (div_ne_zero (pow_ne_zero 2 r.hk.ne_zero)
    (mul_ne_zero (by norm_num) r.hg)) (o.base _ (inv_mem (div_mem (pow_mem (self_mem k) 2)
    (mul_mem (ofNat_mem _ 4) r.hG))))

theorem Point.radius : K^2 = 4*G*Y :=
  (o.curvature.pow 2).transfer (((Image.num q 4).mul o.norm).mul o.y)
    (by
      let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
      have hg := r.hg
      field_simp)

theorem Point.cancel : U^2*G*(4*Y) = 1 :=
  (((o.inv.pow 2).mul o.norm).mul ((Image.num q 4).mul o.y)).transfer (Image.one q)
    (by
      let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
      have hg := r.hg
      have hk := r.hk.ne_zero
      field_simp)

theorem Point.normD : q.δ G = -2*Y*G := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hh := (Image.one q).sub o.u
  rw [sub_zero] at hh
  have ht := ((((Image.num q 2).neg.mul o.y).mul o.norm).mul hh)
  rw [mul_one] at ht
  apply o.norm.diff.transfer ht
  rw [relative_apply, (r.forced_rates r.rH.fixed.D r.G).DG]
  have hp := o.pn
  have hg := r.hg
  field_simp
  ring

theorem Point.yD : q.δ Y = 2*Y*(Y+1) := by
  have hh := (Image.one q).sub o.u
  rw [sub_zero] at hh
  have hk : q.δ K = K := by
    have ht := o.curvature.mul hh
    rw [mul_one] at ht
    apply o.curvature.diff.transfer ht
    rw [relative_apply, r.Dk]
    have hp := o.pn
    field_simp
  have he := congrArg q.δ (o.radius r)
  have h₄ : q.δ 4 = 0 := q.δ.map_natCast 4
  rw [pow_two,Derivation.leibniz,Derivation.leibniz,Derivation.leibniz,hk,h₄,
    o.normD r] at he
  simp only [smul_eq_mul] at he
  apply ((natUnit R 4).mul (o.gUnit r)).mul_left_cancel
  linear_combination -he + 2*o.radius r

theorem Point.w : Marked q p 2 (D p) (first B Y) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have hh := (Image.one q).sub o.u
  rw [sub_zero] at hh
  have ht := o.y.neg.mul hh
  have hb := (o.imag.mul o.beta).mul o.polar
  have he := ht.sub hb
  rw [mul_one, show J*B*(-J) = B by linear_combination -B*o.sq] at he
  rw [Marked,show D p = _ from (r.forced_rates r.rH.fixed.D r.G).components.1]
  have hr : j*rotation p T j = Speed.beta p T*p⁻¹ := by
    unfold rotation Speed.beta
    change j*(-j*(Joint.spin p T*p⁻¹)/Tilt.norm p T) = Joint.spin p T/Tilt.norm p T*p⁻¹
    rw [← mul_div_assoc,← mul_assoc, show j*(-j) = 1 by linear_combination -o.sign.sq]
    ring
  rw [hr] at he
  unfold first
  convert he using 1
  unfold alpha
  have hp := o.pn
  field_simp
  ring

end

end QS.ParticularAlg.Signed
