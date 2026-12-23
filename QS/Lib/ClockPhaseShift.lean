module

public import QS.Lib.ClockPhaseLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Shifted Riccati at a pole of F. The large signed component of p,Y
determines the sign. At a zero of K we first rule out Kp tending to zero.
Thus bounded G gives (p-jY)/K regular even before estimating the shift. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

structure Frame (u : Curve) (r L : ℂ) : Prop where
  common : u.Common r L
  real : conj u.g = u.g
  kg : u.LaurentKG r L
  angle : u.A ∈ rational u

def Bad (u : Curve) (v : Place) := v.o u.z = 0 ∧ u.F ∉ v.reg

def q (u : Curve) (j : ℂ) := u.p - c j*u.Y

structure Signed (u : Curve) (v : Place) (j : ℂ) : Prop where
  sq : j^2 = -1
  pole : u.p ∉ v.reg
  bound : q u j / u.K ∈ v.reg

theorem norm_id (u : Curve) (hj : j^2 = -1) :
    u.G = q u j * (u.p + c j*u.Y) := by
  rw [q,mul_comm (u.p-_),← sq_sub_sq,mul_pow,← map_pow,hj,map_neg,map_one,G]
  ring

theorem near_num (v : Place) (n : ℕ) : Near v (n:Ser) (n:ℂ) := by
  simpa only [map_natCast] using Near.const v n

theorem near_two (v : Place) : Near v 2 2 := by simpa using near_num v 2
theorem near_one (v : Place) : Near v 1 1 := by simpa using near_num v 1
theorem near_zero (v : Place) : Near v 0 0 := by simpa using Near.const v 0

theorem ratio_sign (u : Curve) (hp : u.p ∉ v.reg) (hg : u.G ∈ v.reg) :
    ∃ j : ℂ, j^2 = -1 ∧ Near v (u.p⁻¹*(u.p+c j*u.Y)) 2 := by
  have hn : u.p ≠ 0 := fun h => hp (Or.inl h)
  have hi := v.small_inv (lt_of_not_ge (fun h => hp (Or.inr h)))
  have ht := (hi.mul hi.regular).mul hg
  rw [G,← sq,mul_add,← mul_pow,inv_mul_cancel₀ hn,one_pow,← mul_pow] at ht
  have he : v.small ((u.p⁻¹*u.Y-c Complex.I)*(u.p⁻¹*u.Y+c Complex.I)) := by
    rwa [mul_comm (_-_),← sq_sub_sq,← map_pow,Complex.I_sq,map_neg,map_one,sub_neg_eq_add,add_comm]
  obtain ⟨j,hj,h⟩ : ∃ j : ℂ, j^2 = -1 ∧ Near v (u.p⁻¹*u.Y) (-j) := by
    rcases he.factor with hx | hx
    · exact ⟨-Complex.I,by rw [neg_sq,Complex.I_sq],by rwa [neg_neg]⟩
    exact ⟨Complex.I,Complex.I_sq,by rwa [Near,map_neg,sub_neg_eq_add]⟩
  refine ⟨j,hj,?_⟩
  rw [mul_add,inv_mul_cancel₀ hn,mul_left_comm]
  simpa only [mul_neg,← sq,hj,neg_neg,one_add_one_eq_two] using
    (near_one v).add ((Near.const v j).mul h)

theorem shift_eq_A (u : Curve) (j : ℂ) :
    u.shift j = c u.n * ((u.A-c j)/u.K) := by
  rw [shift,map_mul,A]
  have hk := u.nK
  have hn := u.cn
  field_simp

theorem shift_pole (hp : Bad u v) (hk : u.K ∈ v.reg) (hj : j^2 = -1) :
    u.shift j ∉ v.reg := by
  intro hr
  have hb := v.reg.add_mem (v.reg.mul_mem
    (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2) (v.const j)) (v.const u.n)) hr)
    (v.reg.mul_mem hk (v.reg.add_mem (v.reg.pow_mem hr 2) (v.reg.pow_mem (v.const u.n) 2)))
  rw [← u.shifted_f hj] at hb
  have he := v.reg.mul_mem (v.reg.pow_mem (v.inv_const u.n) 2) hb
  rw [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 u.cn),Curve.f] at he
  apply hp.2
  simpa only [map_ofNat,mul_div_cancel_left₀ _ two_ne] using v.div_const he 2

namespace Frame

variable (h : Frame u r L)
include h

theorem K : u.K ∈ rational u := (rational_KG h.kg).1

theorem x : u.x ∈ rational u := by
  simpa only [Curve.A,div_mul_cancel₀ _ u.cn,mul_div_cancel_left₀ _ u.nK] using
    div_mem (mul_mem h.angle (C_mem _ u.n)) h.K

theorem F : u.F ∈ rational u := by
  unfold Curve.F
  exact div_mem (add_mem (mul_mem h.K (add_mem (one_mem _)
    (div_mem (pow_mem h.x _) (pow_mem (C_mem _ _) _)))) (inv_mem h.K)) (ofNat_mem _ 2)

theorem p : u.p ∈ rational u := by
  rw [u.pn]
  have hm := div_mem (rational_D h.K)
    (mul_mem (ofNat_mem (rational u) 2) h.K)
  rw [u.DK,mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.nK)] at hm
  exact add_mem hm h.x

theorem Y : u.Y ∈ rational u := by
  have hm := sub_mem (rational_D h.x) (add_mem (pow_mem h.x 2)
    (mul_mem (pow_mem (C_mem (rational u) u.n) 2) (sub_mem (one_mem _) (pow_mem (inv_mem h.K) 2))))
  rw [u.Dx,add_sub_cancel_left] at hm
  simpa only [div_mul_cancel₀ _ u.nK,mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.cn)] using
    div_mem (mul_mem hm h.K) (mul_mem (ofNat_mem (rational u) 2) (C_mem _ u.n))

theorem ordinary (hv : v.o u.z = 0) : u.K ∈ v.reg ∧ u.G ∈ v.reg := by
  have hr {f : Ser} {a b d : ℂ}
      (he : f = c a+(c b*u.z^2+c d*u.z)+laurentConj (c b*u.z^2+c d*u.z)) : f ∈ v.reg := by
    rw [he]
    simp only [map_add,map_mul,map_pow,conj_c,u.phase.star]
    have hz : u.z ∈ v.reg := Or.inr hv.ge
    have hi := v.inv_mem hv.le
    exact v.reg.add_mem (v.reg.add_mem (v.const _) (v.reg.add_mem
      (v.reg.mul_mem (v.const _) (v.reg.pow_mem hz _)) (v.reg.mul_mem (v.const _) hz)))
      (v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem hi _))
        (v.reg.mul_mem (v.const _) hi))
  obtain ⟨⟨a,_,ha⟩,b,_,hb⟩ := h.kg
  have hk := hr ha
  have hg := hr hb
  rw [scaledK,mul_pow,← Curve.K] at hk
  rw [scaledG] at hg
  have hi := v.reg.pow_mem (v.inv_const u.n) 2
  simpa only [inv_pow,inv_mul_cancel_left₀ (pow_ne_zero 2 u.cn)] using
    And.intro (v.reg.mul_mem hi hk) (v.reg.mul_mem hi hg)

theorem point (hb : Bad u v) : ∃ a : ℂ, At u v a := center hb.1 h.F hb.2

theorem unit_signed (hb : Bad u v) (hu : v.o u.K = 0) : ∃ j : ℂ, Signed u v j := by
  obtain ⟨a,ha⟩ := h.point hb
  have hi := v.inv_mem hu.le
  have hp : u.p ∉ v.reg := by
    intro hr
    have hP := v.div_const (v.reg.mul_mem (ha.Dreg h.K (Or.inr hu.ge)) hi) 2
    rw [u.DK,mul_right_comm,mul_inv_cancel_right₀ u.nK,map_ofNat,mul_div_cancel_left₀ _ two_ne] at hP
    have hx := v.reg.sub_mem hr hP
    rw [u.pn,add_sub_cancel_left] at hx
    exact shift_pole hb (Or.inr hu.ge) Complex.I_sq
      (v.reg.sub_mem hx (v.div_mem (v.const _) hu.le))
  have hg := (h.ordinary hb.1).2
  obtain ⟨j,hj,ht⟩ := ratio_sign u hp hg
  have hn : u.p ≠ 0 := fun e => hp (Or.inl e)
  have hh := Place.small.unit ht (by norm_num)
  have hq := v.reg.mul_mem hg (v.inv_mem hh.2.le)
  rw [norm_id _ hj,mul_inv,inv_inv,mul_assoc,mul_left_comm (u.p+_),mul_inv_cancel₀
    (right_ne_zero_of_mul hh.1),mul_one] at hq
  have hh' := v.small_inv (lt_of_not_ge (fun e => hp (Or.inr e)))
  refine ⟨j,hj,hp,v.div_mem ?_ hu.le⟩
  simpa only [mul_inv_cancel_right₀ hn] using v.reg.mul_mem hq hh'.regular

theorem Kp_not_small (hb : Bad u v) (hz : v.small u.K) :
    ¬ v.small (u.K*u.p) := by
  intro hp
  obtain ⟨a,hs⟩ := h.point hb
  have ha : u.A ∈ v.reg := by
    have hh := v.reg.sub_mem (v.reg.mul_mem (ofNat_mem _ 2) hp.regular)
      (hs.Dreg h.K hz.regular)
    rw [u.speed_form,← mul_assoc,sub_sub_cancel] at hh
    simpa only [map_mul,map_ofNat,mul_div_cancel_left₀ _
      (mul_ne_zero two_ne u.cn)] using v.div_const hh (2*u.n)
  obtain ⟨b,hb'⟩ := hs.residue h.angle ha
  have hn := u.cn
  have hk := u.nK
  have hy : v.small (u.K*u.Y) := by
    have hh := ((hz.mul hz.regular).mul (h.ordinary hb.1).2).sub (hp.mul hp.regular)
    rw [← sq,← sq,G,mul_add,← mul_pow,← mul_pow,add_sub_cancel_left,pow_two] at hh
    exact hh.factor.elim id id
  have he : u.K * derivative ℂ u.A - 2*u.A*(u.K*u.p) - c u.n*u.K^2 - 2*(u.K*u.Y) =
      -(c u.n*(u.A^2+1)) := by
    rw [u.pn]
    unfold Curve.A
    rw [div_eq_mul_inv,derivative_mul,derivative_mul,derivative_inv hn,derivative_C,u.DK,u.Dx]
    field_simp
    ring
  have hh := (((hz.mul (hs.Dreg h.angle ha)).sub (hp.mul
    (v.reg.mul_mem (ofNat_mem _ 2) ha))).sub ((hz.mul hz.regular).mul (v.const u.n))).sub
      (hy.mul (ofNat_mem _ 2))
  rw [mul_comm (u.K*u.p),← sq,mul_comm (u.K^2),mul_comm (u.K*u.Y),he] at hh
  have hj : b^2 = -1 := by
    have hh' : v.small (c u.n*(u.A^2+1)) := by simpa only [neg_neg] using! Higher.neg hh v.law
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp
      (((Near.const v u.n).mul (hb'.sq.add (near_one v))).eq (Near.zero.mpr hh'))).resolve_left u.nn)
  have hd : ¬ v.small (derivative ℂ u.K) := by
    rw [u.speed_form]
    have h₀ : v.small (2*u.K*u.p) := by
      rw [mul_assoc,mul_comm]; exact hp.mul (ofNat_mem _ 2)
    exact ((Near.zero.mpr h₀).sub
        (((near_two v).mul (Near.const v u.n)).mul hb')).nz
          (by simp [u.nn,show b ≠ 0 by intro e; simp [e] at hj])
  apply shift_pole hb hz.regular hj
  rw [shift_eq_A]
  exact v.reg.mul_mem (v.const _) (hs.divide h.K hz hd
    (sub_mem h.angle (C_mem _ _)) hb')

theorem zero_signed (hb : Bad u v) (hz : v.small u.K) :
    ∃ j : ℂ, Signed u v j := by
  have hkp := h.Kp_not_small hb hz
  have hp : u.p ∉ v.reg := fun he => hkp (hz.mul he)
  have hg := (h.ordinary hb.1).2
  obtain ⟨j,hj,ht⟩ := ratio_sign u hp hg
  have hi := v.inv_mem (le_of_not_gt fun he => hkp (Or.inr he))
  have hh := Place.small.unit ht (by norm_num)
  have hn : u.p ≠ 0 := fun e => hp (Or.inl e)
  have hq := v.reg.mul_mem hg (v.reg.mul_mem hi (v.inv_mem hh.2.le))
  rw [norm_id _ hj,← mul_inv,mul_assoc u.K, mul_inv_cancel_left₀ hn,
    mul_inv,mul_assoc,mul_left_comm (u.p+_),mul_inv_cancel₀ (right_ne_zero_of_mul hh.1),
    mul_one] at hq
  exact ⟨j,hj,hp,by rwa [div_eq_mul_inv]⟩

end Frame
end
end QS.ClockCurve.Curve.PhaseTest
