module

public import QS.Proofs.PlaceSpinLiftSpinData
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! No early spin errors. The test stops at 1/2 for the first two
speeds, before the first possible fractional resonance. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case} {R : ℚ}

namespace Data

variable (l : Data h v x p Y e j t b)
include l

theorem equation : -(p-x)*E h k⁻¹ x = x^2 +
    algebraMap ℂ F (e 2)^2*(1-k⁻¹^4)+2*algebraMap ℂ F (e 2)*(k⁻¹*(k⁻¹*Y)) := by
  have hm := l.rows.motion
  have hs : p-x ≠ 0 := by
    intro hg
    exact h.diff_k_ne (by rw [hm.speed,hg,mul_zero])
  rw [E,h.diff_inv _ hm.nk,hm.speed,mul_div_cancel_left₀ _ hm.nk,
    mul_div_cancel_right₀ _ l.rows.nz,mul_div_cancel₀ _ (neg_ne_zero.mpr hs),hm.tilt]
  have hk := hm.nk
  field_simp

theorem tilt_zero (hr : Range b R) (hf : Frame h v k⁻¹ 0 0 f 0 0 R)
    (hz : v k⁻¹ < v f)
    (hx : Rep v 0 0 f x ⟨j*e 2,0,0,X⟩)
    (hp : Rep v 0 0 f (p-x) ⟨j*e 2*b.speed,0,0,P⟩)
    (hy : Rep v 0 0 f (k⁻¹*Y) ⟨t,0,0,U⟩) : X = 0 := by
  have z : Rep v 0 0 f k⁻¹ (Four.scalar 0) := by simpa [Rep,vec,Four.scalar] using hz
  have hE := ((hf.const (-1)).mul hf hp).mul hf (hx.euler hf)
  have hz2 := z.mul hf z
  have hn := hf.const (e 2)
  have he := (hx.mul hf hx).add (((hn.mul hf hn).mul hf ((hf.const 1).add
    ((hf.const (-1)).mul hf (hz2.mul hf hz2)))).add (((hf.const 2).mul hf hn).mul hf (z.mul hf hy)))
  have ht := hE.add ((hf.const (-1)).mul hf he)
  rw [map_neg,map_one,neg_one_mul,l.equation] at ht
  have hs := ht.last hf (by
    convert hf.fp using 1
    rw [← map_zero v]
    congr 1
    simp only [map_neg,map_one,map_ofNat]
    ring)
  norm_num [Four.plus,Four.scalar,Four.times,Four.eul] at hs
  apply mul_left_cancel₀ (mul_ne_zero l.nj (nonresonant hr))
  linear_combination -hs

theorem initial_zero (hr : Range b R) (hf : Frame h v k⁻¹ 0 0 f 0 0 R)
    (hz : v k⁻¹ < v f)
    (hx : Rep v 0 0 f x ⟨j*e 2,0,0,X⟩)
    (hp : Rep v 0 0 f (p-x) ⟨j*e 2*b.speed,0,0,P⟩)
    (hy : Rep v 0 0 f (k⁻¹*Y) ⟨t,0,0,U⟩) : X = 0 ∧ P = 0 ∧ U = 0 := by
  have ht := l.tilt_zero hr hf hz hx hp hy
  subst X
  let d := P / (j*e 2)
  let s := U / t
  let a := args e j t R d s
  have ha : Model.Fit h x p Y (pencil b.r (Formula.x 10) (Formula.x 11)) a e (Rep v 0 0 f) := by
    refine l.fit (X := 0) (Spec.action ?_ ?_) (Spec.short l.rows.sz ?_) (l.parameters R d s)
      (by simp [val]) rfl rfl ?_ ?_ ?_
    · simpa [val,args] using hf
    · simpa [J.atC,J.const,val,Rep,vec] using hz
    · exact lt_of_le_of_lt (by
        rw [show (4:ℕ) = 3+1 from rfl,pow_succ,map_mul]
        exact mul_le_of_le_one_left zero_le (reg_pow l.rows.sz.le _)) hz
    · simpa using hx
    · simpa [d,mul_div_cancel₀ _ l.nj] using hp
    · simpa [s,mul_div_cancel₀ _ l.ht] using hy
  obtain ⟨hP,hU⟩ := rank (l.legal R d s) l.ht hr rfl (ha.vanish q_bound l.rows.q)
    (ha.vanish c_bound l.rows.C) (ha.vanish m_bound l.rows.m)
  change P / (j*e 2) = 0 at hP
  change U / t = 0 at hU
  simp [l.nj,l.ht] at hP hU
  exact ⟨rfl,hP,hU⟩

theorem high :
    High v k⁻¹ (x-algebraMap ℂ F (j*e 2)) ∧
    High v k⁻¹ ((p-x)-algebraMap ℂ F (j*e 2*b.speed)) ∧
    High v k⁻¹ (k⁻¹*Y-algebraMap ℂ F t) := by
  obtain ⟨f,R,d,X,P,U,hs,hx,hp,hy,hd⟩ := LiftJet.choose h l.rows.place l.rows.nz l.rows.sz
    (x := x-algebraMap ℂ F (j*e 2)) (y := (p-x)-algebraMap ℂ F (j*e 2*b.speed))
    (t := k⁻¹*Y-algebraMap ℂ F t) (m := 0) (by rw [pow_zero,map_one]; exact l.tilt) (by rw [pow_zero,map_one]; exact l.speed)
    (by rw [pow_zero,map_one]; exact l.spin)
  have hf : High v k⁻¹ f := by
    rcases hd with ⟨-,rfl,-⟩ | ⟨rfl,h₁,h₂,hn⟩
    · rw [show (0+1 : ℕ) = 1 from rfl,pow_one]; exact l.zero.high
    by_contra ht
    have hh : v k⁻¹ ≤ v (f^2) := by rw [map_pow]; exact le_of_not_gt ht
    rw [← ord_le (pow_ne_zero _ hs.nf) hs.nz,(ord_isOrder v).pow hs.nf] at hh
    have hr : R ≤ 1/2 := by
      rw [hs.ratio,div_le_iff₀ ((ord_pos hs.nz).mpr hs.sz)]
      norm_num at hh; linarith
    have hz : v k⁻¹ < v f := by
      simpa only [Nat.zero_add,pow_one] using (show v (k⁻¹^(0+1)) < v f by
        have h0 := hs.limit
        rw [limit_zero,map_div₀,div_lt_one₀ hs.fp] at h0
        exact h0)
    apply hn
    apply l.initial_zero ⟨by simpa using h₁,.inl hr⟩ (hs.one h) hz
    · simpa [Rep,vec,←sub_sub] using (err hs.nf).mp hx
    · simpa [Rep,vec,←sub_sub] using (err hs.nf).mp hp
    · simpa [Rep,vec,←sub_sub] using (err hs.nf).mp hy
  have aux {a : F} {b : ℂ} (ha : HasLimit v (a/f) b) : High v k⁻¹ a := by
    have he := ha.reg hs.place
    rw [map_div₀,div_le_one₀ hs.fp] at he
    exact hf.mono he
  exact ⟨aux hx,aux hp,aux hy⟩

end Data
end
end QS.PressurePlace.LiftJet.Spin
