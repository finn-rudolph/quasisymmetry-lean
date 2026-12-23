module

public import QS.Proofs.PlaceMixtureTwo
public import QS.Lib.ParticularPlaceSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The three pole parts at a spin pole, retaining their constant terms for the quadratic comparison.
Here z = 1/k. The dimensionless second coefficients A, B and W are
the coefficients of (t z/n)² in X, V and U. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t n r X P U A B W : ℂ}

theorem squareStep (hv : IsPlace v) (nz : z ≠ 0) (sz : v z < 1) :
    Step v z (z^2) 1 2 1 := by
  refine ⟨hv,nz,sz,pow_ne_zero _ nz,?_,?_,?_⟩
  · rw [sq,map_mul,pow_one]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr nz)) sz
  · change HasLimit v (z^2/z^2) 1
    rw [div_self (pow_ne_zero _ nz)]
    simp [HasLimit]
  rw [(ord_isOrder v).pow nz,mul_div_cancel_right₀ _ ((ord_pos nz).mpr sz).ne']
  norm_num

theorem Rep.polar {y : F} {a b d : ℂ} {H : Four ℂ} (nk : k ≠ 0)
    (hx : Rep v k⁻¹ 0 (k⁻¹^2) x H) (hy : k⁻¹^2*y = x)
    (ha : H.a = a) (hb : H.b = b) (hd : H.d = d) :
    HasLimit v (y-algebraMap ℂ F a*k^2-algebraMap ℂ F b*k) d := by
  rw [← ha,← hb,← hd]
  rw [Rep,← hy] at hx
  simp only [vec,mul_zero,add_zero,← sub_sub] at hx
  have hh := (err (pow_ne_zero 2 (inv_ne_zero nk))).mpr hx
  convert hh using 1
  field_simp
  <;> ring

namespace Spin

structure Jets (v : Valuation F ℤᵐ⁰) (k x p Y : F) (j t n r X P U A B W : ℂ) : Prop where
  tilt : Rep v k⁻¹ 0 (k⁻¹^2) x ⟨j*n,j*t*X,0,j*t^2/n*A⟩
  speed : Rep v k⁻¹ 0 (k⁻¹^2) (p-x) ⟨j*n*r,j*t*(P-X),0,j*t^2/n*(B-A)⟩
  spin : Rep v k⁻¹ 0 (k⁻¹^2) (k⁻¹*Y) ⟨t,t^2/n*U,0,t^3/n^2*W⟩

theorem Two.jets (l : Two v k x p Y j t n r X P U)
    (nj : j ≠ 0) (nn : n ≠ 0) (ht : t ≠ 0) :
    ∃ A B W, Jets v k x p Y j t n r X P U A B W := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨w,hw⟩⟩ := l
  let c := j*t^2/n
  let d := t^3/n^2
  have nc : c ≠ 0 := div_ne_zero (mul_ne_zero nj (pow_ne_zero _ ht)) nn
  have nd : d ≠ 0 := div_ne_zero (pow_ne_zero _ ht) (pow_ne_zero _ nn)
  refine ⟨a/c,b/c+a/c,w/d,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ nc]; exact ha
  · rw [add_sub_cancel_right,mul_div_cancel₀ _ nc]; exact hb
  · rw [mul_div_cancel₀ _ nd]; exact hw

open QS.PressurePlace.Spin

def principal (n t X : ℂ) := -2*t*X/n
def offset (n g X A : ℂ) := -g/n^2*(2*A+X^2)

namespace Jets

variable (l : Jets v k x p Y j t n r X P U A B W)
    (fr : Frame h v k⁻¹ k⁻¹ 0 (k⁻¹^2) 1 0 2)
include l fr

omit fr in
theorem tiltP :
    Rep v k⁻¹ 0 (k⁻¹^2) p ⟨j*n*(1+r),j*t*P,0,j*t^2/n*B⟩ := by
  have hp := l.tilt.add l.speed
  rw [add_sub_cancel] at hp
  convert hp using 1
  simp only [Four.plus,Four.mk.injEq]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem coord (hj : j^2 = -1) (nn : n ≠ 0) :
    HasLimit v (param n k x-algebraMap ℂ F (principal n t X)*k) (offset n (t^2) X A) := by
  have nk : k ≠ 0 := by simpa using fr.nz
  have hN : algebraMap ℂ F n ≠ 0 := by simpa using nn
  have hz : Rep v k⁻¹ 0 (k⁻¹^2) k⁻¹ ⟨0,1,0,0⟩ := by simpa [Rep,vec] using fr.fp
  have hz₂ := Rep.mul fr hz hz
  have hx₂ := Rep.mul fr l.tilt l.tilt
  have hf := ((fr.const 1).add (Rep.mul fr (fr.const ((n^2)⁻¹)) hx₂)).add
    (Rep.mul fr hz₂ hz₂)
  suffices HasLimit v (param n k x-algebraMap ℂ F 0*k^2-algebraMap ℂ F (principal n t X)*k)
      (offset n (t^2) X A) by simpa only [map_zero,zero_mul,sub_zero] using this
  apply hf.polar nk
  · unfold param Fast.coord
    simp only [map_pow,map_one,map_inv₀,map_div₀,map_ofNat]
    field_simp
    <;> ring
  all_goals simp only [Four.scalar,Four.times,Four.plus,principal,offset,zero_add,add_zero,
    zero_mul,mul_zero,one_mul,mul_one]
  all_goals field_simp
  all_goals try ring_nf
  all_goals rw [hj] <;> ring

theorem norm (hj : j^2 = -1) (nn : n ≠ 0) :
    HasLimit v (p^2+Y^2-algebraMap ℂ F (t^2)*k^2-algebraMap ℂ F (2*t^3/n*U)*k)
      (-(1+r)^2*n^2 + t^4/n^2*(2*W+U^2)) := by
  have nk : k ≠ 0 := by simpa using fr.nz
  have hz : Rep v k⁻¹ 0 (k⁻¹^2) k⁻¹ ⟨0,1,0,0⟩ := by simpa [Rep,vec] using fr.fp
  have hp := l.tiltP
  have h₁ := Rep.mul fr (Rep.mul fr hz hz) (Rep.mul fr hp hp)
  apply (h₁.add (Rep.mul fr l.spin l.spin)).polar nk
  · field_simp <;> ring
  all_goals simp only [Four.times,Four.plus,zero_add,add_zero,zero_mul,mul_zero,
    one_mul,mul_one]
  all_goals field_simp <;> ring_nf
  all_goals rw [hj] <;> ring

theorem product (hj : j^2 = -1) (nn : n ≠ 0) :
    HasLimit v (mixed n k x p Y + algebraMap ℂ F ((1+r)*n^2)*k^2 -
      algebraMap ℂ F (n*t*(1-(1+r)*X-P))*k) (-t^2*(B+(1+r)*A+X*P-U)) := by
  have nk : k ≠ 0 := by simpa using fr.nz
  have hz : Rep v k⁻¹ 0 (k⁻¹^2) k⁻¹ ⟨0,1,0,0⟩ := by simpa [Rep,vec] using fr.fp
  have h₁ := Rep.mul fr l.tilt (l.tiltP)
  have h₂ := Rep.mul fr (fr.const n) (Rep.mul fr hz l.spin)
  rw [← sub_neg_eq_add,← neg_mul,← map_neg]
  apply (h₁.add h₂).polar nk
  · unfold mixed
    field_simp <;> ring
  all_goals simp only [Four.scalar,Four.times,Four.plus,zero_add,add_zero,zero_mul,mul_zero,
    one_mul]
  all_goals field_simp <;> ring_nf
  all_goals rw [hj] <;> ring

end Jets
end Spin
end
end QS.PressurePlace.LiftJet
