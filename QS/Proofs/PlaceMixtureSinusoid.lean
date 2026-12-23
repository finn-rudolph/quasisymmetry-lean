module

public import QS.Proofs.PlaceMixtureDouble
public import QS.Proofs.PlaceMixtureParity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! From the two compactness relations to the exact sinusoid. The two coordinate identities avoid
square roots of curvature. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open PressurePlace.Spin
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y y z t : F} {h : Curve F k} {n a V r w d b c M : ℂ}


structure Sinusoid (h : Curve F k) (x p t z : F) (n r a V M : ℂ) : Prop where
  na : a ≠ 0
  nm : M ≠ 0
  nv : V ≠ 0
  v1 : V ≠ 1
  square : a^2 = M^2*V*(V-1)
  moves : h.diff t ≠ 0
  circle : z^2 = t*(1-t) + algebraMap ℂ F M
  dt : h.diff t = algebraMap ℂ F (n*r)*z
  dz : h.diff z = algebraMap ℂ F (n*r)*(1-2*t)/2
  curvature : algebraMap ℂ F a*k^2 = t*(t-algebraMap ℂ F V)-algebraMap ℂ F (V*M)
  tilt : algebraMap ℂ F a*(k^2*x) = algebraMap ℂ F n*(t-algebraMap ℂ F V)*z
  pitch : algebraMap ℂ F a*(k^2*p) = algebraMap ℂ F n*((1+algebraMap ℂ F r)*(t-algebraMap ℂ F V)+algebraMap ℂ F (r*V/2))*z

theorem start_sine (m : Motion h n x p Y) (ha : a ≠ 0) (nr : r ≠ 0)
    (hk : k^2 = algebraMap ℂ F a*(param n k x-algebraMap ℂ F c)^2+algebraMap ℂ F b)
    (hr : diffPart h x p n r V = 0)
    (hd : d = c+V/(2*a)) (hy : y = param n k x-algebraMap ℂ F d)
    (hz : z = algebraMap ℂ F a*h.diff y/algebraMap ℂ F (n*r)) :
    h.diff y ≠ 0 ∧ k^2*x = algebraMap ℂ F n*y*z ∧ (y*z)^2 = k^2*(y+algebraMap ℂ F d-k^2)-1 := by
  have hn : algebraMap ℂ F n ≠ 0 := by simpa using m.nn
  have hn' : algebraMap ℂ F r ≠ 0 := by simpa using nr
  have ha' : algebraMap ℂ F a ≠ 0 := by simpa using ha
  have nk := m.nk
  have hh := congrArg h.diff hk
  simp only [h.diff_add,h.diff_mul,h.diff_const,h.diff_sq,h.diff_sub,m.speed,zero_mul,zero_add,
    add_zero,sub_zero] at hh
  have he : h.diff y = h.diff (param n k x) := by rw [hy,h.diff_sub,h.diff_const,sub_zero]
  have ny : h.diff y ≠ 0 := by
    intro ht
    rw [← he,ht] at hh
    apply h.diff_k_ne
    rw [m.speed]
    apply mul_left_cancel₀ (mul_ne_zero (show (2:F) ≠ 0 by norm_num) nk)
    rw [hh]
    ring
  have hx : k^2*x = algebraMap ℂ F n*y*z := by
    rw [hz,hy,hd,h.diff_sub,h.diff_const,sub_zero]
    unfold diffPart at hr
    simp only [map_add,map_div₀,map_ofNat,map_mul] at hr ⊢
    field_simp
    <;> linear_combination hh - 2*hr
  refine ⟨ny,hx,?_⟩
  have he' : y*z = k^2*x/algebraMap ℂ F n := by rw [hx,mul_assoc,mul_div_cancel_left₀ _ hn]
  rw [he',hy,sub_add_cancel,param_eq m.nn k x nk,map_inv₀,map_pow]
  field_simp
  <;> ring

theorem sine_curvature (ha : a ≠ 0) (hd : d = c+V/(2*a))
    (hw : w = a*(d-c)^2+b) (hy : y = param n k x-algebraMap ℂ F d)
    (hk : k^2 = algebraMap ℂ F a*(param n k x-algebraMap ℂ F c)^2+algebraMap ℂ F b) :
    k^2 = algebraMap ℂ F w+algebraMap ℂ F V*y+algebraMap ℂ F a*y^2 := by
  have ha' : algebraMap ℂ F a ≠ 0 := by simpa using ha
  rw [hk,hy,hw,hd]
  simp only [map_add,map_mul,map_pow,map_sub,map_div₀,map_ofNat]
  field_simp
  <;> ring

theorem sine_deriv (h : Curve F k) (hs : z^2 = t*(1-t)+algebraMap ℂ F M)
    (hm : h.diff t ≠ 0) (ht : h.diff t = algebraMap ℂ F (n*r)*z) :
    h.diff z = algebraMap ℂ F (n*r)*(1-2*t)/2 := by
  have nz : z ≠ 0 := by intro he; exact hm (by rw [ht,he,mul_zero])
  have he := congrArg h.diff hs
  have h₁ : h.diff 1 = 0 := by simpa using h.diff_const 1
  simp only [h.diff_add,h.diff_sq,h.diff_mul,h.diff_sub,h₁,h.diff_const,ht] at he
  apply mul_left_cancel₀ nz
  linear_combination he/2

theorem sinusoid (m : Motion h n x p Y) (ha : a ≠ 0) (nr : r ≠ 0)
    (hk : k^2 = algebraMap ℂ F a*(param n k x-algebraMap ℂ F c)^2+algebraMap ℂ F b)
    (hr : diffPart h x p n r V = 0)
    (hf : ∀ u : Valuation F ℤᵐ⁰, IsPlace u → u k ≤ 1 → u (h.diff (param n k x)) ≤ 1) :
    ∃ M t z, Sinusoid h x p t z n r a V M := by
  let d := c+V/(2*a)
  let w := a*(d-c)^2+b
  let y := param n k x-algebraMap ℂ F d
  let z := algebraMap ℂ F a*h.diff y/algebraMap ℂ F (n*r)
  let t := algebraMap ℂ F a*y+algebraMap ℂ F V
  let M := a*(d-2*w)
  have he : h.diff y = h.diff (param n k x) := by
    unfold y
    rw [h.diff_sub,h.diff_const,sub_zero]
  obtain ⟨ny,hx,hs⟩ := start_sine (y := y) (z := z) m ha nr hk hr (d := d) rfl rfl rfl
  have hK := sine_curvature (y := y) (w := w) ha (d := d) rfl rfl rfl hk
  have hreg (u : Valuation F ℤᵐ⁰) (hu : IsPlace u) (hk' : u k ≤ 1) : u z ≤ 1 := by
    unfold z
    rw [he]
    exact reg_div_unit_or_pole (reg_mul (hu.const_le _) (hf u hu hk'))
      (hu.const_eq (mul_ne_zero m.nn nr)).ge
  obtain ⟨hw,hv,hz⟩ := double_root h ny hK hs hreg
  obtain ⟨nm,nv,hv',haw,h₂⟩ := double_consts ha hw hv
  have hn' : algebraMap ℂ F (n*r) ≠ 0 := by simpa using mul_ne_zero m.nn nr
  have hd : h.diff t = algebraMap ℂ F a*h.diff y := by
    unfold t
    rw [h.diff_add,h.diff_mul,h.diff_const,h.diff_const,zero_mul,zero_add,add_zero]
  have ht : h.diff t = algebraMap ℂ F (n*r)*z := hd.trans (mul_div_cancel₀ _ hn').symm
  have hm : h.diff t ≠ 0 := by rw [hd]; exact mul_ne_zero (by simpa using ha) ny
  have hp : z^2 = t*(1-t)+algebraMap ℂ F M := by
    rw [hz]
    unfold t M quadTail
    simp only [map_mul,map_sub,map_ofNat]
    ring
  refine ⟨M,t,z,ha,nm,nv,hv',h₂,hm,hp,ht,sine_deriv h hp hm ht,?_,?_,?_⟩
  · have hh : algebraMap ℂ F a*algebraMap ℂ F w = -(algebraMap ℂ F V*algebraMap ℂ F M) := by
      rw [← map_mul,haw,neg_mul,map_neg,map_mul]
    rw [hK,map_mul]
    unfold t
    linear_combination hh
  · rw [hx]
    unfold t
    ring
  have hd' : algebraMap ℂ F a*h.diff (param n k x) = algebraMap ℂ F (n*r)*z := by rw [← he,← hd,ht]
  unfold diffPart at hr
  unfold t
  simp only [map_mul,map_div₀,map_ofNat] at hr hd' ⊢
  linear_combination algebraMap ℂ F a*hr + algebraMap ℂ F a*(1+algebraMap ℂ F r)*hx + algebraMap ℂ F V/2*hd'

end
end QS.PressurePlace.LiftJet.Spin
