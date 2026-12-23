module

public import QS.Proofs.PlaceSpinLiftSpinRes
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! First coefficients in the spin normalization. The local coordinate
here stays 1/k. The factors t/n convert to the scaled coordinate. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open scoped LaurentSeries WithZero

noncomputable section

structure Coeff {F : IntermediateField ℂ ℂ⸨X⸩} {k : F} (h : Curve F k)
    (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ) (j t : ℂ) (b : Case)
    (X P U : ℂ) : Prop where
  data : Data h v x p Y e j t b
  tilt : Proj h v k⁻¹ x ⟨j*e 2,0,0,j*t*X⟩
  speed : Proj h v k⁻¹ (p-x) ⟨j*e 2*b.speed,0,0,j*t*(P-X)⟩
  spin : Proj h v k⁻¹ (k⁻¹*Y) ⟨t,0,0,t^2/e 2*U⟩

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t X P U : ℂ} {b : Case}

theorem Data.coeff (l : Data h v x p Y e j t b) : ∃ X P U, Coeff h v x p Y e j t b X P U := by
  obtain ⟨hx,hp,hy⟩ := l.high
  obtain ⟨a,ha⟩ := Proj.exists_proj l.zero h hx
  obtain ⟨d,hd⟩ := Proj.exists_proj l.zero h hp
  obtain ⟨u,hu⟩ := Proj.exists_proj l.zero h hy
  have hn := mul_ne_zero (show j ≠ 0 from left_ne_zero_of_mul l.nj) l.ht
  have ht := div_ne_zero (pow_ne_zero 2 l.ht) l.rows.motion.nn
  refine ⟨a/(j*t),d/(j*t)+a/(j*t),u/(t^2/e 2),l,?_,?_,?_⟩
  · rw [mul_div_cancel₀ _ hn]; exact ha
  · rw [add_sub_cancel_right,mul_div_cancel₀ _ hn]; exact hd
  · rw [mul_div_cancel₀ _ ht]; exact hu

private theorem Proj.sub {z f g : F} {a b : Four ℂ} (l : AtZero v z)
    (hf : Proj h v z f a) (hg : Proj h v z g b) :
    Proj h v z (f-g) (a.plus (Four.times 0 0 (Four.scalar (-1)) b)) := by
  simpa [sub_eq_add_neg] using Proj.add hf (Proj.prod l (Proj.const l (-1)) hg)

namespace Coeff

theorem tilt_eq (m : Coeff h v x p Y e j t b X P U) : (2+b.speed)*X = 2 := by
  have l := m.data.zero
  have c := fun a => Proj.const (h := h) l a
  have z := Proj.param (h := h) l
  have hn := c (e 2)
  have he := Proj.prod l (Proj.prod l (c (-1)) m.speed) (Proj.eul l m.tilt)
  have hh := Proj.prod l (Proj.prod l hn hn)
    (Proj.sub l (c 1) (Proj.short (h := h) l 4 (by decide)))
  have ht := Proj.prod l (Proj.prod l (c 2) hn) (Proj.prod l z m.spin)
  have h₀ := Proj.sub l he (Proj.add (Proj.add (Proj.prod l m.tilt m.tilt) hh) ht)
  rw [map_neg,map_one,neg_one_mul,m.data.equation,map_ofNat,←sq,←sq,sub_self] at h₀
  have hs := Proj.last l h₀
  norm_num [Four.times,Four.eul,Four.plus,Four.scalar] at hs
  apply mul_left_cancel₀ (mul_ne_zero m.data.rows.motion.nn m.data.ht)
  linear_combination hs + e 2*t*(2+b.speed)*X*m.data.hj

theorem resonance (m : Coeff h v x p Y e j t .full 2 P U) : P = U := by
  let c := algebraMap ℂ F
  let w := (x-c (j*e 2))/k⁻¹
  have l := m.data.zero
  have hw : k⁻¹*w = x - c (j*e 2) := mul_div_cancel₀ _ l.nz
  obtain ⟨d,hd⟩ := Proj.exists_proj l h (m.data.high_div hw)
  have C := fun a => Proj.const (h := h) l a
  have z := Proj.param (h := h) l
  have hz3 := Proj.prod l (Proj.prod l z z) z
  have ca := C (j*e 2)
  have cn := C (e 2)
  have ed := Proj.eul l hd
  have ha := Proj.prod l ca (Proj.sub l ed hd)
  have hb := Proj.add (Proj.prod l z (Proj.prod l hd hd))
    (Proj.prod l (Proj.add m.speed ca) (Proj.add ed hd))
  have hc := Proj.sub l hb (Proj.prod l (Proj.prod l cn cn) hz3)
  have ht := Proj.prod l (Proj.prod l (C 2) cn) m.spin
  have hv := Proj.sub l ha (Proj.add hc ht)
  rw [m.data.divided hw,map_ofNat,←sq,←sq,←sq,←pow_succ,sub_self] at hv
  have hh := Proj.last l hv
  norm_num [Four.times,Four.eul,Four.plus,Four.scalar,Case.speed] at hh
  have hn := m.data.rows.motion.nn
  field_simp at hh
  apply mul_left_cancel₀ (pow_ne_zero 2 m.data.ht)
  linear_combination hh/2 + t^2*P*m.data.hj

end Coeff
end
end QS.PressurePlace.LiftJet.Spin
