module

public import QS.Lib.ClockPhaseTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The two-pair reversal. When L = 2 write X = w + w* + 2,
U = i(w - w*), w = rz. Then n²K = gX²+d and, after removal,
n²J = gXU+a. All lower coefficients here are real. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}
variable {k : ℂ}

theorem Two.index (p : Two u a b) (h : Frame u r L) (ht : Tests u k) : L = 2 := by
  let f := u.scaledG - c u.g * (u.scaledK-c u.n^2*c k)
  let e := 2*u.g^2*(L-2)*r
  have hf : f = c u.n^2*(u.G-c u.g*(u.K-c k)) := by
    unfold f
    rw [scaledK,scaledG,mul_pow,← Curve.K]
    ring
  have hs : laurentConj f = f := by
    rw [hf,map_mul,map_pow,u.cn',map_sub,u.cG,map_mul,conj_c,h.real,map_sub,u.cK,conj_c,ht.real]
  have hm : f ∈ rational u := by
    rw [hf]
    exact mul_mem (pow_mem (C_mem _ _) _) (sub_mem (rational_KG h.kg).2
      (mul_mem (C_mem _ _) (sub_mem h.K (C_mem _ _))))
  have ho : Ordinary u.z f := by
    intro v hv
    rw [hf]
    obtain ⟨hk,hg⟩ := h.ordinary hv
    exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (v.reg.sub_mem hg
      (v.reg.mul_mem (v.const _) (v.reg.sub_mem hk (v.const _))))
  have hz (v : Place) (hb : Bad u v) : v.small f := by
    rw [hf,mul_comm,mul_comm (c u.g)]
    exact ((p.poles h ht hb).2.2.sub ((show v.small (u.K-c k) from ht.value _ hb).mul
      (v.const _))).mul (v.reg.pow_mem (v.const _) _)
  have he (v : Place) (hv : v.o u.z < 0) : f - c e * u.z ∈ v.reg := by
    have hh := h.principal hv
    convert v.reg.add_mem (v.reg.sub_mem hh.2 (v.reg.mul_mem (v.const u.g) hh.1))
      (v.reg.mul_mem (v.reg.mul_mem (v.const u.g) (v.reg.pow_mem (v.const u.n) 2)) (v.const k)) using 1
    unfold f e topG topK
    simp only [map_mul,map_sub,map_pow,map_ofNat,map_one]
    ring
  have hi (v : Place) (hv : v.o u.z < 0) : f/u.z ∈ v.reg := by
    have hr := v.reg.add_mem (v.div_mem (he v hv) hv.le) (v.const e)
    rwa [sub_div,mul_div_cancel_right₀ _ u.nz,sub_add_cancel] at hr
  obtain ⟨d,hd⟩ := p.divide h hm hs ho (fun v hv => by
    rw [sq,← div_div]; exact v.div_mem (hi v hv) hv.le) hz
  obtain ⟨v,hv⟩ := u.phase.pole
  have hd' : d = 0 := by
    have hh := (Near.const v d).mul ((Pair.leading (a := a) hv).mul (Pair.leading (a := b) hv))
    rw [div_mul_div_comm,← productLine,← mul_div_assoc,← hd,← div_div] at hh
    have ht' : v.small (f/u.z/u.z) := by
      rw [div_eq_mul_inv,mul_comm]; exact (v.small_inv hv).mul (hi v hv)
    exact (mul_eq_zero.mp (hh.eq (Near.zero.mpr ht'))).resolve_right
      (mul_ne_zero ((map_ne_zero _).mpr p.left.nz) ((map_ne_zero _).mpr p.right.nz))
  have hl := (v.small_inv hv).mul (he v hv)
  rw [hd,hd',map_zero,zero_mul,zero_sub,
    show u.z⁻¹ * -(c e * u.z) = c (-e) by rw [map_neg]; field_simp [u.nz]] at hl
  have hx := (mul_eq_zero.mp (neg_eq_zero.mp hl.const_zero)).resolve_right h.common.coeff.nr
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left
    (mul_ne_zero two_ne_zero (pow_ne_zero _ h.common.coeff.ng)))

def X (u : Curve) (r : ℂ) := u.phaseAt r + laurentConj (u.phaseAt r) + 2
def U (u : Curve) (r : ℂ) := c Complex.I*(u.phaseAt r - laurentConj (u.phaseAt r))

theorem X_star (u : Curve) (r : ℂ) : laurentConj (X u r) = X u r := by
  rw [X,map_add,map_add,map_ofNat,laurentConj_laurentConj,add_comm (laurentConj _)]

theorem U_star (u : Curve) (r : ℂ) : laurentConj (U u r) = U u r := by
  rw [U,map_mul,map_sub,laurentConj_laurentConj,conj_c,Complex.conj_I,map_neg]
  ring

theorem DX (u : Curve) (r : ℂ) : derivative ℂ (X u r) = c u.n*U u r := by
  rw [X,map_add,map_add,u.phaseD,u.phaseDstar,← map_ofNat c 2,derivative_C,U,map_mul]
  ring

theorem norm_X (u : Curve) (r : ℂ) : U u r^2 + (X u r-2)^2 = 4*c (radius r) := by
  rw [X,U,mul_pow,ci_sq,← u.phaseProd]
  ring

theorem low_ord (r : ℂ) (hv : v.o u.z = 0) : X u r ∈ v.reg ∧ U u r ∈ v.reg := by
  have hx : u.phaseAt r ∈ v.reg := v.reg.mul_mem (v.const _) (Or.inr hv.ge)
  have hy : laurentConj (u.phaseAt r) ∈ v.reg := by
    rw [u.phaseStar]
    exact v.reg.mul_mem (v.const _) (v.inv_mem hv.le)
  exact ⟨v.reg.add_mem (v.reg.add_mem hx hy) (ofNat_mem _ 2),
    v.reg.mul_mem (v.const _) (v.reg.sub_mem hx hy)⟩

theorem low_end (r : ℂ) (hv : v.o u.z < 0) :
    Near v (X u r/u.z) r ∧ Near v (U u r/u.z) (Complex.I*r) := by
  have hi := v.small_inv hv
  have hy : laurentConj (u.phaseAt r) ∈ v.reg := by
    rw [u.phaseStar]
    exact v.reg.mul_mem (v.const _) hi.regular
  have hz : u.phaseAt r/u.z = c r := mul_div_cancel_right₀ _ u.nz
  constructor
  · rw [Near,X,add_assoc,add_div,hz,add_sub_cancel_left,div_eq_mul_inv,mul_comm]
    exact hi.mul (v.reg.add_mem hy (ofNat_mem _ 2))
  rw [Near,U,mul_div_assoc,sub_div,hz,map_mul,mul_sub,sub_right_comm,sub_self,zero_sub,
    div_eq_mul_inv,← mul_assoc,mul_comm]
  exact Higher.neg (hi.mul (v.reg.mul_mem (v.const Complex.I) hy)) v.law

theorem Frame.square (h : Frame u r 2) :
    ∃ d : ℂ, conj d = d ∧ c u.n^2*u.K = c u.g*X u r^2+c d := by
  obtain ⟨z,hz,he⟩ := h.kg.1
  refine ⟨z-u.g*(2*radius r+4),?_,?_⟩
  · rw [map_sub,map_mul,h.real,map_add,map_mul,map_ofNat,map_ofNat,radius,map_mul,
      starRingEnd_self_apply,hz,mul_comm (conj r)]
  rw [scaledK,mul_pow,← Curve.K] at he
  rw [he,topK,X,map_add laurentConj,map_mul laurentConj,map_mul laurentConj,
    map_pow laurentConj,conj_c,conj_c,u.phase.star,u.phaseStar,radius,phaseAt]
  simp only [map_mul,map_pow,map_ofNat,map_add,map_sub,h.real]
  field_simp [u.nz]
  ring

theorem rate_K (hu : c u.n^2*u.K = c u.g*X u r^2+c d) :
    c u.n^2 * derivative ℂ u.K = 2*c u.g * X u r * c u.n * U u r := by
  have he := congrArg (derivative ℂ) hu
  rw [derivative_mul,← map_pow c,derivative_C,zero_mul,zero_add,map_add,derivative_C,
    derivative_mul,derivative_C,derivative_pow,DX] at he
  rw [map_pow] at he
  norm_num only [Nat.cast_one,one_add_one_eq_two,pow_one] at he
  linear_combination he

end
end QS.ClockCurve.Curve.PhaseTest
