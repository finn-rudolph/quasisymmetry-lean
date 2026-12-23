module

public import QS.Proofs.PlaceMixtureLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! No fractional powers between two and three. Only tilt needs
a third coefficient to regularize the quadratic pole relation. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t n r X P U A B W : ℂ}

theorem cubeStep (hv : IsPlace v) (nz : z ≠ 0) (sz : v z < 1) :
    Step v z (z^3) 2 3 1 := by
  refine ⟨hv,nz,sz,pow_ne_zero _ nz,?_,?_,?_⟩
  · rw [pow_succ,map_mul]
    exact mul_lt_of_lt_one_right (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (pow_ne_zero _ nz))) sz
  · change HasLimit v (z^3/z^3) 1
    rw [div_self (pow_ne_zero _ nz)]
    simp [HasLimit]
  rw [(ord_isOrder v).pow nz,mul_div_cancel_right₀ _ ((ord_pos nz).mpr sz).ne']
  norm_num

def start (z : F) (a b c : ℂ) := algebraMap ℂ F a + algebraMap ℂ F b*z + algebraMap ℂ F c*z^2

theorem readThird {a b c d : ℂ} (nf : f ≠ 0)
    (hx : HasLimit v ((x-start z a b c)/f) d) : Rep v z (z^2) f x ⟨a,b,c,d⟩ := by
  rw [err nf,sub_sub] at hx
  exact hx

namespace Spin

variable {b : Case}

theorem Common.third (l : Common h v x p Y e j t b)
    (m : Jets v k x p Y j t (e 2) b.speed X P U A B W) :
    ∃ a, Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3) x ⟨j*e 2,j*t*X,j*t^2/e 2*A,a⟩ := by
  obtain ⟨f,r,d,a,q,s,st,ha,hq,hs,hh⟩ := LiftJet.choose h (m := 2)
    (x := x-start k⁻¹ (j*e 2) (j*t*X) (j*t^2/e 2*A))
    (y := p-x-start k⁻¹ (j*e 2*b.speed) (j*t*(P-X)) (j*t^2/e 2*(B-A)))
    (t := k⁻¹*Y-start k⁻¹ t (t^2/e 2*U) (t^3/e 2^2*W))
    l.rows.place l.rows.nz l.rows.sz
    (by simpa only [start,Rep,vec,mul_zero,add_zero] using m.tilt)
    (by simpa only [start,Rep,vec,mul_zero,add_zero] using m.speed)
    (by simpa only [start,Rep,vec,mul_zero,add_zero] using m.spin)
  rcases hh with ⟨-,rfl,-⟩ | ⟨rfl,h₁,h₂,he⟩
  · exact ⟨a,readThird st.nf ha⟩
  norm_num at h₁ h₂
  have hh : v (k⁻¹^4) < v f := by
    rw [← ord_lt st.nf (pow_ne_zero _ st.nz),(ord_isOrder v).pow st.nz]
    have h₄ : r < 4 := by linarith
    rw [st.ratio,div_lt_iff₀ ((ord_pos st.nz).mpr st.sz)] at h₄
    simpa using h₄
  have hz : Variation v k⁻¹ (k⁻¹^2) f k⁻¹ (Four.scalar 0) :=
    ⟨1,0,by simpa [Rep,vec,Four.scalar] using st.fp⟩
  have hj := l.fraction h₂ h₁.ne' (st.three h) hz hh ⟨_,_,readThird st.nf ha⟩
    ⟨_,_,readThird st.nf hq⟩ ⟨_,_,readThird st.nf hs⟩ he
  rcases hj.2.2 with ⟨hr,_⟩|⟨hr,_⟩ <;> linarith

open PressurePlace.Spin

theorem Common.param_error (l : Common h v x p Y e j t b)
    (m : Jets v k x p Y j t (e 2) b.speed X P U A B W) :
    v (k*(param (e 2) k x-algebraMap ℂ F (offset (e 2) (t^2) X A) -
      algebraMap ℂ F (principal (e 2) t X)*k)) ≤ 1 := by
  obtain ⟨a,hx⟩ := l.third m
  have nk := l.rows.motion.nk
  have nn := l.rows.motion.nn
  have hN : algebraMap ℂ F (e 2) ≠ 0 := by simpa using nn
  have fr := (cubeStep l.rows.place l.rows.nz l.rows.sz).three h
  have hz : Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3) k⁻¹ ⟨0,1,0,0⟩ := by simpa [Rep,vec] using fr.fp
  have hz₂ := Rep.mul fr hz hz
  have hx₂ := Rep.mul fr hx hx
  have hf := ((fr.const 1).add (Rep.mul fr (fr.const ((e 2^2)⁻¹)) hx₂)).add
    (Rep.mul fr hz₂ hz₂)
  suffices ∀ {y : F} {H : Four ℂ}, Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3) y H →
      y = k⁻¹^2*param (e 2) k x → H.a = 0 →
      H.b = principal (e 2) t X → H.c = offset (e 2) (t^2) X A →
      v (k*(param (e 2) k x-algebraMap ℂ F (offset (e 2) (t^2) X A) -
        algebraMap ℂ F (principal (e 2) t X)*k)) ≤ 1 by
    apply this hf
    · unfold param Fast.coord
      simp only [map_pow,map_one,map_inv₀,map_div₀,map_ofNat]
      field_simp
      <;> ring
    all_goals simp only [Four.scalar,Four.times,Four.plus,principal,offset,zero_add,add_zero,
      zero_mul,mul_zero,one_mul,mul_one]
    all_goals field_simp <;> ring_nf
    all_goals rw [l.hj] <;> ring
  intro y H hh hy ha hb hc
  rw [Rep,vec,hy,ha,hb,hc,map_zero,zero_add,← sub_sub] at hh
  have h₀ := ((err fr.nf).mpr hh).reg fr.place
  convert h₀ using 2
  field_simp
  <;> ring

end Spin
end
end QS.PressurePlace.LiftJet
