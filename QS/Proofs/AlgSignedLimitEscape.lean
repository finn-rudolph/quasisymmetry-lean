module

public import QS.Proofs.AlgSignedLimitFastRate
public import QS.Proofs.AlgSignedLimitRescale
public import QS.Proofs.AlgSignedLimitTied
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exclusion of the two charts with a vanishing radial scale at the
second place. If a and g have equal order the rate fixes that order. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open MomentField ActiveClock

variable {R : Type} [Field R] [Algebra ℂ R] {K G a b w : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {W d c : ℂ}
  (p : Clock K E o)

theorem large_dom {h W d : ℂ} (hp : 0 < W.re) (e : Table 0 1 1 W h d 1 0 0) : False := by
  obtain ⟨h₁,h₂⟩ := huge_dom e
  rcases mul_eq_zero.mp h₁ with hh|hh
  · subst h
    have : W = 0 := by linear_combination h₂/28
    simp [this] at hp
  · have he : h = 1/2 := by linear_combination hh/2
    rw [he] at h₂
    have : W = -1/4 := by linear_combination h₂/18
    norm_num [this] at hp

theorem large_nonzero {d g : ℂ} (hp : 0 < W.re) (hg : g ≠ 0)
    (e : Table 0 1 1 W 2 d g 0 d) : False := by
  have h₀ := (huge_unit hg e).2
  rcases mul_eq_zero.mp h₀ with hw|hw
  · simp [hw] at hp
  · rw [eq_neg_of_add_eq_zero_left hw] at hp
    norm_num at hp

variable (hg : G ≠ 0)
  (e : Equations E a 1 1 w (radial E G) (accel E G) (normed K G)
      (algebraMap ℂ R d) (direction K c))
  (ha : Tend p a 0) (hw : Tend p w W) (hp : 0 < W.re)
  (hr : vel E a 1 a = a*(w-1))

include p hg e ha hw hp hr

theorem escape_small (ho : 0 < o (normed K G)) : False := by
  have h₀ : Tend p (normed K G) 0 := Tend.small.mpr (.inr ho)
  have h₁ := Tend.one p
  have hq {ρ : R} {F L D : ℂ} := compare_rows (ρ := ρ) (F := F) (L := L) (D := D)
    p e hg ha h₁ h₁ hw
  have he := hq (ρ := 1) (F := 0) (L := 0) (D := d)
    (by rw [one_mul];exact h₀) (by rw [one_mul];exact ha)
    (by rw [one_mul,one_pow,mul_one];exact Tend.const _ _)
  have hd := huge_profile he
  subst d
  have hd' (ρ : R) : Tend p (ρ*(algebraMap ℂ R 0*1^2)) 0 := by
    rw [map_zero,zero_mul,mul_zero];exact Tend.zero _
  have hn := p.gn hg
  by_cases ht : Higher o a (o (normed K G))
  · have hh : Tend p ((normed K G)⁻¹ * a) 0 := by
      rw [Tend.small,mul_comm,←div_eq_mul_inv]
      rcases ht with hz|hz
      · exact .inl (by rw [hz,zero_div])
      by_cases hz' : a = 0
      · exact .inl (by rw [hz',zero_div])
      exact .inr (by rw [p.order.div hz' hn];linarith)
    exact large_dom hp (hq (by rw [inv_mul_cancel₀ hn];exact Tend.one p) hh (hd' _))
  have ha' : a ≠ 0 := fun hz => ht (.inl hz)
  have hor : o a ≤ o (normed K G) := le_of_not_gt fun hn => ht (.inr hn)
  have ho' : o (a⁻¹*normed K G) = -o a+o (normed K G) := by
    rw [p.order.mul _ _ (inv_ne_zero ha') hn,p.order.inv ha']
  obtain ⟨g,hg'⟩ := p.ring_mem (y := a⁻¹*normed K G) (.inr (by linarith))
  have hu := hq hg' (L := 1) (by rw [inv_mul_cancel₀ ha'];exact h₁) (hd' _)
  rcases hor.lt_or_eq with he|he
  · have hzero : Tend p (a⁻¹*normed K G) 0 := Tend.small.mpr (.inr (by linarith))
    rw [hg'.unique hzero] at hu
    exact huge_small hu
  have hx : (a-1)*(E a/a) = w-1 := by
    change (a-1)*E a = _ at hr
    rw [←mul_div_assoc,hr,mul_div_cancel_left₀ _ ha']
  have hh := ((ha.sub h₁).mul (p.log ha')).transfer (hw.sub h₁) hx
  rw [he,p.ord_normed hg] at hh
  push_cast at hh
  have hw' : (growth o G:ℂ) = 3-W := by linear_combination -hh
  rw [hw'] at hu
  exact huge_tied hu

omit hr in
theorem escape_large (ho : o (normed K G) < 0) : False := by
  have hn := p.gn hg
  have hi : Tend p (normed K G)⁻¹ 0 := Tend.small.mpr (.inr (by
    rw [p.order.inv hn];linarith))
  exact large_dom hp (compare_rows p e hg ha (Tend.one p) (Tend.one p) hw
    (ρ := (normed K G)⁻¹) (F := 1)
    (by rw [inv_mul_cancel₀ hn];exact Tend.one p)
    (by simpa only [zero_mul] using hi.mul ha)
    (by simpa only [zero_mul] using hi.mul ((Tend.const p d).mul ((Tend.one p).pow 2))))

theorem escape : False := by
  rcases lt_trichotomy (o (normed K G)) 0 with ho|ho|ho
  · exact escape_large p hg e ha hw hp ho
  · obtain ⟨g,hg'⟩ := p.ring_mem (OrdGe.of_eq ho)
    have ht := compare_rows (ρ := 1) (F := g) (L := 0) (D := d) p e hg ha
      (Tend.one p) (Tend.one p) hw (by rw [one_mul];exact hg') (by rw [one_mul];exact ha)
      (by rw [one_mul,one_pow,mul_one];exact Tend.const _ _)
    have hh : growth o G = 2 := by linarith [p.ord_normed hg]
    rw [hh,Rat.cast_ofNat] at ht
    exact large_nonzero hp (hg'.nonzero (p.gn hg) ho) ht
  exact escape_small p hg e ha hw hp hr ho

end

end QS.ParticularAlg.ConicEnd
