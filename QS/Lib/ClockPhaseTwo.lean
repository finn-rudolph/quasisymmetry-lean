module

public import QS.Lib.ClockPhaseEnds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Two distinct pairs. Division by their two real linear factors
turns the common K-value and the vanishing G-value into identities. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

structure Tests (u : Curve) (k : ℂ) : Prop where
  real : conj k = k
  value : ∀ v, Bad u v → Near v u.K k
  localTest : ∀ v, Bad u v → ∃ j, Signed u v j ∧
    ((v.small (derivative ℂ u.K) ∧ v.small u.K) ∨ (v.small u.G ∧ v.small (q u j/u.K)))

variable {k : ℂ}

structure Two (u : Curve) (a b : ℂ) : Prop where
  left : Pair u a
  right : Pair u b
  disjoint : ∀ v : Place, v.o u.z = 0 → v.small (T u a) → ¬ v.small (T u b)

def productLine (u : Curve) (a b : ℂ) := T u a*T u b

theorem different (p : Pair u a) (p' : Pair u b) (hb : At u v b) (he : ¬ v.small (T u a)) :
    Two u a b := by
  refine ⟨p,p',fun w hw h₁ h₂ => ?_⟩
  have hn : ∀ w, At u w b → ¬ w.small (T u a) := by
    intro w hh h
    rcases T_root p.nz hh.ord h with ht|ht
    · exact he (by rw [← hh.eq ht]; exact hb.T_small)
    have h' := hh.bar.eq ht
    apply he
    rw [← bar_small v (T_star u a),← h']
    exact hb.bar.T_small
  rcases T_root p'.nz hw h₂ with hh|hh
  · exact hn _ hh h₁
  exact hn _ hh ((bar_small w (T_star u a)).mpr h₁)

namespace Two
variable (p : Two u a b)
include p

theorem nz : productLine u a b ≠ 0 := mul_ne_zero p.left.nzT p.right.nzT

theorem info (hv : v.o u.z = 0) (ht : v.small (productLine u a b)) :
    Bad u v ∧ Simple v (productLine u a b) := by
  have h₁ (x y : ℂ) (hx : Pair u x) (_hy : Pair u y)
      (hs : v.small (T u x)) (hn : ¬ v.small (T u y)) :
      Bad u v ∧ ¬ v.small (derivative ℂ (T u x*T u y)) := by
    have hp := hx.bad_at hv hs
    have hr : derivative ℂ (T u y) ∈ v.reg := by
      rw [DT,slope]
      exact v.reg.mul_mem (v.const _) (v.reg.mul_mem (v.const _)
        (v.reg.sub_mem (v.reg.mul_mem (v.const _) (Or.inr hv.ge))
          (v.reg.mul_mem (v.const _) (v.inv_mem hv.le))))
    refine ⟨hp,fun hh => ?_⟩
    rw [derivative_mul] at hh
    have hd := hh.sub (hs.mul hr)
    rw [add_sub_cancel_right] at hd
    exact (hx.simple hv hs).2 (hd.factor.resolve_right hn)
  have he : Bad u v ∧ ¬ v.small (derivative ℂ (productLine u a b)) := by
    rcases Place.small.factor ht with h|h
    · exact h₁ a b p.left p.right h (p.disjoint v hv h)
    rw [productLine,mul_comm]
    exact h₁ b a p.right p.left h (fun hn => p.disjoint v hv hn h)
  exact ⟨he.1,ht,he.2⟩

theorem divide (h : Frame u r L) (hf : f ∈ rational u) (hc : laurentConj f = f)
    (ho : Ordinary u.z f) (hi : ∀ v : Place, v.o u.z < 0 → f/u.z^2 ∈ v.reg)
    (hz : ∀ v, Bad u v → v.small f) :
    ∃ d : ℂ, f = c d * productLine u a b := by
  have hr : laurentConj (f/productLine u a b) = f/productLine u a b := by
    rw [map_div₀,hc,productLine,map_mul,T_star,T_star]
  have hr' : Ordinary u.z (f/productLine u a b) := by
    intro v hv
    by_cases ht : v.small (productLine u a b)
    · obtain ⟨hb,hh⟩ := p.info hv ht
      obtain ⟨x,hx⟩ := h.point hb
      exact hx.divide (mul_mem (T_rat u a) (T_rat u b)) hh.1 hh.2 hf (hz v hb)
    exact v.div_mem (ho v hv) (le_of_not_gt fun hh => ht (Or.inr hh))
  have hi' (v : Place) (hv : v.o u.z < 0) : f/productLine u a b ∈ v.reg := by
    have hx := ((Pair.leading (a := a) hv).inv ((map_ne_zero _).mpr p.left.nz)).reg
    have hy := ((Pair.leading (a := b) hv).inv ((map_ne_zero _).mpr p.right.nz)).reg
    convert v.reg.mul_mem (hi v hv) (v.reg.mul_mem hx hy) using 1
    rw [productLine]
    field_simp [u.nz,p.left.nzT,p.right.nzT]
  obtain ⟨d,hd,_⟩ := u.phase.constant hr hr' hi'
  exact ⟨d,(div_eq_iff p.nz).mp hd⟩

theorem factor (h : Frame u r L) (ht : Tests u k) :
    ∃ d, d ≠ 0 ∧ u.K-c k = c d * productLine u a b := by
  obtain ⟨d,hd⟩ := p.divide h (sub_mem h.K (C_mem _ k)) (by rw [map_sub,u.cK,conj_c,ht.real])
    (fun v hv => v.reg.sub_mem (h.ordinary hv).1 (v.const _))
    (fun v hv => by
      rw [sub_div]
      refine v.reg.sub_mem (h.endK hv).reg ?_
      rw [div_eq_mul_inv,← inv_pow]
      exact v.reg.mul_mem (v.const _) (v.reg.pow_mem (v.inv_mem hv.le) _)) ht.value
  refine ⟨d,?_,hd⟩
  intro he
  rw [he,map_zero,zero_mul,sub_eq_zero] at hd
  exact u.DK_ne (by rw [hd,derivative_C])

theorem poles (h : Frame u r L) (ht : Tests u k) (hb : Bad u v) :
    v.small (productLine u a b) ∧ Simple v (u.K-c k) ∧ v.small u.G := by
  obtain ⟨d,hn,hd⟩ := p.factor h ht
  have hv : v.small (u.K-c k) := ht.value v hb
  have hw := hv
  rw [hd] at hw
  have hm := hw.factor.resolve_left fun he => hn he.const_zero
  have hu := (p.info hb.1 hm).2.2
  have hh : ¬ v.small (derivative ℂ (u.K-c k)) := by
    rw [hd,derivative_mul,derivative_C,zero_mul,zero_add]
    exact fun he => hu (he.factor.resolve_left fun hx => hn hx.const_zero)
  refine ⟨hm,⟨hv,hh⟩,?_⟩
  rw [map_sub,derivative_C,sub_zero] at hh
  obtain ⟨_,_,he⟩ := ht.localTest v hb
  exact (he.resolve_left fun he => hh he.1).1

end Two
end
end QS.ClockCurve.Curve.PhaseTest
