module

public import QS.Lib.ClockPhasePair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! End comparisons for corrected tilt numerators. A real rational
function with no ordinary poles and growth at most linear at the ends
is a first harmonic plus a constant. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem order_ends (hf : f ∈ rational u) (hn : f ≠ 0) :
    ∃ k : ℤ, ∀ v : Place, v.o u.z < 0 → v.o f = k*v.o u.z := by
  refine (rational_factors (P := fun x => x ≠ 0 ∧
    ∃ k : ℤ, ∀ v : Place, v.o u.z < 0 → v.o x = k*v.o u.z) ?_ ?_ ?_ ?_ hf hn).2
  · exact fun a h => ⟨(map_ne_zero c).mpr h,0,fun v _ => by rw [v.trivial a h];norm_num⟩
  · intro a
    refine ⟨sep u a,1,fun v hv => ?_⟩
    rw [Int.cast_one,one_mul,sub_eq_add_neg]
    exact (v.law.add_exact u.nz rfl (v.mem.mp (v.reg.neg_mem (v.const a))) hv).2
  · rintro x y ⟨hx,i,hi⟩ ⟨hy,j,hj⟩
    exact ⟨mul_ne_zero hx hy,i+j,fun v hv => by rw [v.law.mul _ _ hx hy,hi v hv,hj v hv,
      Int.cast_add,add_mul]⟩
  · rintro x y ⟨hx,i,hi⟩ ⟨hy,j,hj⟩
    exact ⟨div_ne_zero hx hy,i-j,fun v hv => by rw [v.law.div hx hy,hi v hv,hj v hv,
      Int.cast_sub,sub_mul]⟩

theorem sine (hf : f ∈ rational u) (hc : laurentConj f = f) (ho : Ordinary u.z f)
    (hi : ∀ v : Place, v.o u.z < 0 → f/u.z ∈ v.reg) :
    ∃ b e : ℂ, f = c b + c e*u.z + c (conj e)*u.z⁻¹ ∧ conj b = b := by
  obtain ⟨w,hw⟩ := u.phase.pole
  have hm := div_mem hf (mem_adjoin_simple_self ℂ u.z)
  obtain ⟨e,he⟩ := w.residue (algebraic_of_mem hm) (hi w hw) u.nz hw.ne
  suffices hh : ∀ v : Place, v.o u.z < 0 → f - c e*u.z ∈ v.reg by
    obtain ⟨b,hb,hb'⟩ := u.phase.sine hc ho hh
    exact ⟨b,e,hb,hb'⟩
  intro v hv
  rw [show f-c e*u.z = (f/u.z-c e)*u.z by rw [sub_mul,div_mul_cancel₀ _ u.nz]]
  by_cases hn : f/u.z-c e = 0
  · rw [hn,zero_mul]; exact v.reg.zero_mem
  obtain ⟨k,hk⟩ := order_ends (sub_mem hm (C_mem _ _)) hn
  have hp := he.resolve_left hn
  rw [hk w hw] at hp
  have hk' : (k:ℚ) < 0 := neg_of_mul_pos_left hp hw.le
  have ht : k < 0 := by exact_mod_cast hk'
  exact Or.inr (by rw [v.law.mul _ _ hn u.nz,hk v hv,← add_one_mul]
                   exact mul_nonneg_of_nonpos_of_nonpos (by exact_mod_cast (show k+1 ≤ 0 by omega)) hv.le)

theorem lift_rat (h : Frame u r L) (ht : t ∈ rational u) : lift u t ∈ rational u :=
  add_mem h.angle (div_mem (mul_mem h.K (div_mem (rational_D ht) ht)) (C_mem _ _))

theorem Frame.principal (h : Frame u r L) (hv : v.o u.z < 0) :
    IntegralTop (⟨v,hv⟩ : EndPlace u) r L := by
  obtain ⟨⟨_,_,ha⟩,_,_,hb⟩ := h.kg
  exact ⟨Branch.principal ha, Branch.principal hb⟩

theorem Frame.endK (h : Frame u r L) (hv : v.o u.z < 0) :
    Near v (u.K/u.z^2) (u.g*r^2/u.n^2) := by
  have hm := ((h.principal hv).1 : u.scaledK-u.topK r L ∈ v.reg)
  have hi := v.small_inv hv
  have hx := (hi.mul hi.regular).mul hm
  have hh := hx.add (hi.mul (v.const (2*u.g*L*r)))
  rw [Near,map_div₀,map_pow c u.n]
  convert hh.mul (v.reg.pow_mem (v.inv_const u.n) 2) using 1
  rw [scaledK,mul_pow,← Curve.K,topK]
  have hn := u.cn
  field_simp [u.nz]
  ring

theorem Frame.invK (h : Frame u r L) (hv : v.o u.z < 0) :
    (u.K/u.z^2)⁻¹ ∈ v.reg :=
  ((h.endK hv).inv (div_ne_zero (mul_ne_zero h.common.coeff.ng
    (pow_ne_zero _ h.common.coeff.nr)) (pow_ne_zero _ u.nn))).reg

theorem Frame.angle_bound (h : Frame u r L) (hv : v.o u.z < 0) :
    (u.A+c Complex.I*u.K)/u.z ∈ v.reg := by
  have hh := h.principal hv
  have ha := hh.angle (h.common _)
  have hx := v.reg.add_mem (v.div_mem (v.reg.add_mem ha
    (v.reg.mul_mem (v.const Complex.I) hh.1)) hv.le)
      (v.reg.mul_mem (v.const Complex.I) (v.const (2*u.g*r)))
  convert v.reg.mul_mem (v.reg.pow_mem (v.inv_const u.n) 2) hx using 1
  rw [scaledA,scaledK,mul_pow,← Curve.K,topA,topF]
  have hn := u.cn
  field_simp [u.nz]
  ring

theorem Pair.linear (p : Pair u a) (h : Frame u r L) (hv : v.o u.z < 0) :
    lift u (T u a)/u.z ∈ v.reg := by
  have ht := ((Pair.leading (a := a) hv).inv ((map_ne_zero _).mpr p.nz)).reg
  have hd : slope u a - c Complex.I*T u a ∈ v.reg := by
    convert v.reg.mul_mem (v.const Complex.I) (v.reg.sub_mem (v.const (s a))
      (v.reg.mul_mem (v.reg.mul_mem (ofNat_mem _ 2) (v.const a)) (v.inv_mem hv.le))) using 1
    rw [slope,T,line]
    ring
  convert v.reg.add_mem (h.angle_bound hv)
    (v.reg.mul_mem (v.reg.mul_mem (h.endK hv).reg ht) hd) using 1
  rw [lift,DT]
  have hn := u.cn
  field_simp [u.nz,p.nzT]
  ring

theorem Pair.ratio (p : Pair u a) (h : Frame u r L) (hg : ∀ v, v.o u.z = 0 → Good u (T u a) v) :
    ∃ e : ℂ, (lift u (T u a))^2+1 = c e*u.K ∧ conj e = e ∧ e ≠ 0 := by
  let J := lift u (T u a)
  have hj : laurentConj J = J := lift_star _ (T_star _ _)
  have hr : laurentConj ((J^2+1)/u.K) = (J^2+1)/u.K := by rw [map_div₀,map_add,map_pow,hj,
    map_one,u.cK]
  have hi (v : Place) (hv : v.o u.z < 0) : (J^2+1)/u.K ∈ v.reg := by
    convert v.reg.mul_mem (v.reg.add_mem (v.reg.pow_mem (p.linear h hv) 2)
      (v.reg.pow_mem (v.inv_mem hv.le) 2)) (h.invK hv) using 1
    unfold J
    field_simp [u.nz,u.nK]
  obtain ⟨e,he,he'⟩ := u.phase.constant hr (fun v hv => (hg v hv).2) hi
  have heq := (div_eq_iff u.nK).mp he
  refine ⟨e,heq,he',?_⟩
  intro hx
  have hz : (J+c Complex.I)*(J-c Complex.I) = 0 := by
    rw [← sq_sub_sq,ci_sq,sub_neg_eq_add,heq,hx,map_zero,zero_mul]
  have hk : J = 0 := by
    apply mul_left_cancel₀ two_ne
    rcases mul_eq_zero.mp hz with h₀|h₀ <;>
      have h₁ := congrArg laurentConj h₀ <;>
      simp only [map_add,map_sub,hj,conj_c,Complex.conj_I,map_neg,map_zero] at h₁ <;>
      linear_combination h₀+h₁
  rw [hk,hx,map_zero,zero_mul] at heq
  norm_num at heq

end
end QS.ClockCurve.Curve.PhaseTest
