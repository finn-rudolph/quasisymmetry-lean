module

public import QS.Lib.IndependentClockExclusionVariation
public import QS.Lib.IndependentClockExclusionHeavyEnd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.IntermediateField

/-! Choose z=κ/k with Pz tending to one. Both roots of the initial
speed and both signs of the mixed spin are allowed. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock LaurentSeries TaylorField MomentField Site

noncomputable section

structure Frame (u : Site) (i : LinearSpin) extends Parameter u where
  κ : ℂ
  S : ℂ
  k : u.k*z = c κ
  root : κ^2*i.value = 1
  tilt : Higher u.o (u.x*z-1) 0
  spin : Higher u.o (u.Y*z-c S) 0
  small : ∀ j, i = .bounded j → S = 0
  large : i = .large → S^2 = 29/(16*mixed)-4
  profile : κ^2*u.d₀ = 8*κ^2+20*(4+S^2)

variable {u : Site} {i : LinearSpin}

theorem Site.Line.init (h : u.Line i) :
    ∃ S : ℂ, Higher u.o (u.Y/u.P-c S) 0 ∧
      (∀ j, i = .bounded j → S = 0) ∧ (i = .large → S^2 = 29/(16*mixed)-4) ∧
      u.d₀ = 8+20*((4+S^2)*i.value) := by
  cases i with
  | large =>
    obtain ⟨S,hs,he⟩ := h.large rfl
    refine ⟨S,he,by simp,fun _ => hs,?_⟩
    have hl : ¬ Higher u.o u.Y (-1) := by
      intro hy
      have hh := (divide u.ho h.speed.ne hy).mono (show 0 ≤ -1-u.o u.P by
        rw [h.speed.order]; norm_num)
      have ht := hh.sub u.ho he
      rw [sub_sub_cancel] at ht
      exact HahnSeries.C_ne_zero (Line.mixed_ne hs) (u.trivial (C_mem _ _) ht)
    have hh := h.g_large le_rfl hl
    rw [← map_ratCast c] at hh
    rw [h.d_eq le_rfl hh,hs]
    norm_num [LinearSpin.value,dValue,largeG,mixed]
  | bounded j =>
    have hb := h.small j rfl
    have hy := Higher.of_ge hb (show (-1:ℚ) < 0 by norm_num)
    refine ⟨0,?_,fun _ _ => rfl,by simp,?_⟩
    · rw [map_zero,sub_zero]
      exact (divide u.ho h.speed.ne hy).mono (by rw [h.speed.order]; norm_num)
    rw [h.d_eq le_rfl (small_root hy (i := j) h.root)]
    simp [dValue,LinearSpin.value]
    ring

theorem Site.Line.frame (h : u.Line i) : Nonempty (Frame u i) := by
  obtain ⟨y,hy,he⟩ := extract_square h.root
  obtain ⟨S,hs,hl,hg,hd⟩ := h.init
  have hc : u.o (u.P/u.k) = 0 := by rw [u.ho.div h.speed.ne u.kn,h.speed.order,u.ok]; norm_num
  have hn : y ≠ 0 := by
    intro hz
    rw [hz,map_zero,sub_zero] at he
    exact hc.not_gt (he.resolve_left (div_ne_zero h.speed.ne u.kn))
  let z := c y⁻¹/u.k
  have hz : z ≠ 0 := div_ne_zero (HahnSeries.C_ne_zero (inv_ne_zero hn)) u.kn
  have ho : u.o z = 1 := by
    rw [u.ho.div (HahnSeries.C_ne_zero (inv_ne_zero hn)) u.kn,u.ok,
      u.unit (C_mem _ _) (HahnSeries.C_ne_zero (inv_ne_zero hn))]
    norm_num
  have hd' : derivative ℂ z = -u.P*z := by
    unfold z
    rw [div_eq_mul_inv,derivative_mul,derivative_inv u.kn,u.dk,
      show derivative ℂ (c y⁻¹) = 0 from derivative_C _]
    field_simp [u.kn]
    ring
  have hp : Higher u.o (u.P*z-1) 0 := by
    convert Parameter.raise he (u.bounded (C_mem _ y⁻¹)) using 1
    unfold z
    rw [map_inv₀,sub_mul,mul_inv_cancel₀ (show c y ≠ 0 from HahnSeries.C_ne_zero hn)]
    ring
  let t : Parameter u := ⟨z,hz,ho,div_mem (C_mem _ _) u.state_k,hd',h.speed,hp⟩
  have hx : Higher u.o (u.x-u.P) (-1) := by
    simpa [Edge.value] using h.tilt.small
  have hs' := Parameter.raise hs (show OrdGe u.o (u.P*z) 0 from
    (u.ho.ge_mul h.speed.speed.bound (.of_eq ho)).mono (by norm_num))
  refine ⟨t,y⁻¹,S,?_,?_,?_,?_,hl,hg,?_⟩
  · exact mul_div_cancel₀ _ u.kn
  · rw [← hy,inv_pow,inv_mul_cancel₀ (pow_ne_zero 2 hn)]
  · convert ((hx.mul_ge u.ho (.of_eq ho)).mono (show (0:ℚ) ≤ -1+1 by norm_num)).add u.ho hp using 1
    change u.x*z-1 = _
    ring
  · convert hs'.add u.ho (Parameter.raise hp (u.bounded (C_mem _ S))) using 1
    change u.Y*z-c S = _
    field_simp [h.speed.ne]
    ring
  rw [hd,← hy]
  field_simp

end
end QS.ClockExclusion
