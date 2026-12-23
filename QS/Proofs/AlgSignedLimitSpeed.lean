module

public import QS.Lib.ParticularAlgFixed
public import QS.Lib.ParticularAlgTie
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The radial equation without dividing by the unscaled angular
velocity. Here r is the scale, c = 1/p, t = T/p, a = p/r and b = X/r.
The term ΓX²/(pr) is left intact to cover the two charts at once. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Tilt Speed Signed

structure Data (k n x p T i j pp d f U H : Germ) : Prop extends
    Prescribed k n x p T i j pp d f where
  DG : derivative ℂ (norm p T) = (p-x)*U
  DU : derivative ℂ U = (p-x)*H
  hi : Fixed i
  hj : Fixed j
  hpp : Fixed pp
  hd : Fixed d
  hf : Fixed f
  hu : U ∈ alg k
  hh : H ∈ alg k
  hA : 4*U+2*k^2 ≠ 0

def gamma (k d U H : Germ) := 4*H - 2*U + d*k^2
def denom (k n G U c t : Germ) := (4*U + 2*k^2)*t + 4*n*G*k⁻¹^2*c
def lead (k G U H i j : Germ) (t a b q : Germ) :=
  (8*U - 4*H)*a + (8*H - 6*U + 4*G - 4*i^2 - 12*t*j + 6*k^2)*b - q
def errT (k n G U i d : Germ) :=
  -8*n*k⁻¹^2*U - 12*n*k⁻¹^2*G + 4*n*k⁻¹^2*i^2 - 4*n*(1+d)
def err0 (k n G U i pp d f : Germ) :=
  -4*U*(-k⁻¹^4*n^2+n^2) + 8*n^2*k⁻¹^4*G + k⁻¹^2*(n^2*d-8*n*i*G) +
    k^2*n^2*f + 2*n^2*(G-i^2) + 4*n*i - 2*pp
def corr (k n G U i j pp d f c t a b : Germ) :=
  -(6*n*k^2*j*b - 12*n*j*k⁻¹^2*a + errT k n G U i d*t*a +
    err0 k n G U i pp d f*c*a)*t + 2*n*k⁻¹^2*U*(a-b)

def speed (p r : Germ) := derivative ℂ p * p⁻¹ * r⁻¹

variable {k n x p T i j pp d f U H r : Germ}
  (h : Data k n x p T i j pp d f U H)

namespace Data

include h

theorem toRates : Rates k n x p T U H := ⟨h.hg,h.DG,h.DU,h.DX⟩

theorem pn : p ≠ 0 := fun e => h.hp (e.symm ▸ zero_mem (alg k))
theorem xn : x ≠ 0 := fun e =>
  h.hp (conic_tilt h.hG h.hg h.hk.ne_zero h.hn h.hm h.hs h.Dk h.DX (e.symm ▸ zero_mem (alg k)))

theorem euler : relative (p-x) k = k := by rw [relative_apply,h.Dk,mul_div_cancel_right₀ _ h.hs]
theorem eu : relative (p-x) (norm p T) = U := by
  rw [relative_apply,h.DG,mul_div_cancel_left₀ _ h.hs]
theorem eh : relative (p-x) U = H := by rw [relative_apply,h.DU,mul_div_cancel_left₀ _ h.hs]

theorem den_ne :
    denom k n (norm p T) U p⁻¹ (T*p⁻¹) ≠ 0 := by
  have hn := conic_coeff h.hk.ne_zero h.hn h.hm h.hG h.hg h.hu h.hp
  rw [show denom k n (norm p T) U p⁻¹ (T*p⁻¹) = speedCoeff k n T (norm p T) U*p⁻¹ by
    unfold denom speedCoeff; ring]
  exact mul_ne_zero hn (inv_ne_zero h.pn)

private theorem speed_eq :
    speedCoeff k n T (norm p T) U * derivative ℂ p =
      T * ((8*U-4*H)*p^2 + (8*H-6*U+4*norm p T-4*i^2+6*k^2)*p*x - 12*x*T*j -
        gamma k d U H*x^2 - (6*n*k^2*j*x - 12*n*j*k⁻¹^2*p + errT k n (norm p T) U i d*T +
          err0 k n (norm p T) U i pp d f)) + 2*n*k⁻¹^2*U*(p-x)*p := by
  have hq := h.Q
  rw [law, h.toRates.ddG,h.DG] at hq
  have hd := h.DG
  rw [D_norm] at hd
  unfold Speed.equation W Tilt.norm at hq
  unfold speedCoeff gamma errT err0 Tilt.norm
  linear_combination T*hq+2*n*k⁻¹^2*p*hd

theorem scaled (r : Germ) :
    denom k n (norm p T) U p⁻¹ (T*p⁻¹)*speed p r =
      T*p⁻¹*lead k (norm p T) U H i j (T*p⁻¹) (p*r⁻¹) (x*r⁻¹) (gamma k d U H*x^2*p⁻¹*r⁻¹)
        + p⁻¹*corr k n (norm p T) U i j pp d f p⁻¹ (T*p⁻¹) (p*r⁻¹) (x*r⁻¹) := by
  have hp := h.pn
  have hr := h.speed_eq
  unfold speedCoeff at hr
  unfold denom speed lead corr
  linear_combination (norm := (field_simp; ring)) p⁻¹^2*r⁻¹*hr

end Data


end

end QS.ParticularAlg.ConicEnd
