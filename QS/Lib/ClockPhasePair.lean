module

public import QS.Lib.ClockPhaseRemoval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A real first harmonic T for the conjugate pair over a and 1/ā.
There is no choice of square root or rotation of the oscillator here. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

def s (a : ℂ) := a*conj a+1
def height (a : ℂ) := Complex.I*(a*conj a-1)
def line (u : Curve) (a : ℂ) := c (conj a)*u.z+c a*u.z⁻¹
def T (u : Curve) (a : ℂ) := line u a-c (s a)
def slope (u : Curve) (a : ℂ) := c Complex.I*(c (conj a)*u.z-c a*u.z⁻¹)

theorem s_real (a : ℂ) : conj (s a) = s a := by
  rw [s,map_add,map_mul,map_one,starRingEnd_self_apply,mul_comm]

theorem s_ne (a : ℂ) : s a ≠ 0 := by
  rw [s,Complex.mul_conj,← Complex.ofReal_one,← Complex.ofReal_add]
  exact Complex.ofReal_ne_zero.mpr (by linarith [Complex.normSq_nonneg a])

theorem height_conj (a : ℂ) : conj (height a) = -height a := by
  simp only [height,map_mul,Complex.conj_I,map_sub,map_one,starRingEnd_self_apply]
  ring

theorem T_rat (u : Curve) (a : ℂ) : T u a ∈ rational u := by
  have hz := mem_adjoin_simple_self ℂ u.z
  exact sub_mem (add_mem (mul_mem (C_mem _ _) hz) (mul_mem (C_mem _ _) (inv_mem hz))) (C_mem _ _)

theorem T_star (u : Curve) (a : ℂ) : laurentConj (T u a) = T u a := by
  rw [T,line,map_sub,map_add,map_mul,map_mul,conj_c,conj_c,conj_c,u.phase.star,
    map_inv₀,u.phase.star,inv_inv,starRingEnd_self_apply,s_real,add_comm]

theorem T_reg (u : Curve) (a : ℂ) : Ordinary u.z (T u a) := by
  intro v hv
  exact v.reg.sub_mem (v.reg.add_mem (v.reg.mul_mem (v.const _) (Or.inr hv.ge))
    (v.reg.mul_mem (v.const _) (v.inv_mem hv.le))) (v.const _)

theorem Dz_inv (u : Curve) : derivative ℂ u.z⁻¹ = -(c (Complex.I*u.n))*u.z⁻¹ := by
  rw [derivative_inv u.nz,u.Dz]
  field_simp [u.nz]

theorem DT (u : Curve) (a : ℂ) : derivative ℂ (T u a) = c u.n*slope u a := by
  simp only [T,line,slope,map_sub,map_add,derivative_mul,derivative_C,u.Dz,Dz_inv,map_mul c]
  ring

theorem Dslope (u : Curve) (a : ℂ) :
    derivative ℂ (slope u a) = -c u.n*(T u a + c (s a)) := by
  simp only [T,line,slope,map_sub,derivative_mul,derivative_C,u.Dz,Dz_inv,map_mul c]
  linear_combination c u.n*(c (conj a)*u.z+c a*u.z⁻¹)*ci_sq

theorem circle (u : Curve) (a : ℂ) : slope u a ^ 2 + (T u a + c (s a))^2 = c (4*a*conj a) := by
  rw [T,sub_add_cancel,slope,line,mul_pow,ci_sq]
  simp only [map_mul,map_ofNat]
  field_simp [u.nz]
  ring

theorem At.line_near (ha : At u v a) : Near v (line u a) (s a) := by
  have he := ((Near.const v (conj a)).mul ha.z).add ((Near.const v a).mul (ha.z.inv ha.nz))
  rwa [mul_inv_cancel₀ ha.nz,mul_comm (conj a)] at he

theorem At.T_small (ha : At u v a) : v.small (T u a) := ha.line_near

theorem At.height (ha : At u v a) : Near v (slope u a) (PhaseTest.height a) := by
  have he := ((Near.const v (conj a)).mul ha.z).sub ((Near.const v a).mul (ha.z.inv ha.nz))
  rw [mul_inv_cancel₀ ha.nz,mul_comm (conj a)] at he
  exact (Near.const v Complex.I).mul he

theorem T_root (ha : a ≠ 0) (_hv : v.o u.z = 0) (ht : v.small (T u a)) :
    At u v a ∨ At u v.bar a := by
  have he : T u a = -((u.z-c a)*(u.z⁻¹-c (conj a))) := by
    rw [T,line,s,map_add,map_mul,map_one]
    field_simp [u.nz]
    ring
  rw [he] at ht
  have hx : v.small ((u.z-c a)*(u.z⁻¹-c (conj a))) := by
    simpa only [neg_neg] using! Higher.neg ht v.law
  rcases hx.factor with h|h
  · exact Or.inl ⟨ha,h⟩
  refine Or.inr ⟨ha,Or.inr ?_⟩
  change 0 < v.o (laurentConj _)
  rw [map_sub,u.phase.star,conj_c]
  exact h.resolve_left (by
    rw [← u.phase.star,← conj_c,← map_sub]; exact (map_ne_zero _).mpr (sep u a))

theorem bar_small (v : Place) (hf : laurentConj f = f) : v.bar.small f ↔ v.small f := by
  change (f = 0 ∨ 0 < v.o (laurentConj f)) ↔ f = 0 ∨ 0 < v.o f
  rw [hf]

structure Pair (u : Curve) (a : ℂ) : Prop where
  nz : a ≠ 0
  finite : height a ≠ 0
  bad : ∀ v, At u v a → Bad u v

theorem make_pair (h : Frame u r L) (hp : Bad u v) (hs : Signed u v j)
    (ha : At u v a) : Pair u a := by
  refine ⟨ha.nz,mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_),fun w hw =>
    ⟨hw.ord,fun he => hp.2 ((ha.same hw h.F).mpr he)⟩⟩
  intro he
  exact off_circle h hs ha (inv_eq_of_mul_eq_one_left he)

namespace Pair
variable (p : Pair u a)
include p

theorem simple_at (ha : At u v a) : Simple v (T u a) := by
  refine ⟨ha.T_small,?_⟩
  rw [DT]
  exact ((Near.const v u.n).mul ha.height).nz (mul_ne_zero u.nn p.finite)

theorem simple (hv : v.o u.z = 0) (ht : v.small (T u a)) : Simple v (T u a) := by
  rcases T_root p.nz hv ht with h|h
  · exact p.simple_at h
  have hd := (p.simple_at h).2
  rw [bar_small _ (by rw [← derivative_laurentConj,T_star])] at hd
  exact ⟨ht,hd⟩

theorem bad_at (hv : v.o u.z = 0) (ht : v.small (T u a)) : Bad u v := by
  rcases T_root p.nz hv ht with h|h
  · exact p.bad v h
  have hh := (p.bad v.bar h).2
  rw [v.bar_mem,u.cF] at hh
  exact ⟨hv,hh⟩

omit p in
theorem leading (hv : v.o u.z < 0) : Near v (T u a / u.z) (conj a) := by
  have hi := v.small_inv hv
  have hh := hi.mul (v.reg.sub_mem (v.reg.mul_mem (v.const a) hi.regular) (v.const (s a)))
  rw [Near,T,line]
  convert hh using 1
  field_simp [u.nz]
  ring

theorem nzT : T u a ≠ 0 := by
  obtain ⟨w,hw⟩ := u.phase.pole
  intro he
  have hh := leading (a := a) hw
  rw [he,zero_div] at hh
  exact p.nz ((map_eq_zero _).mp (hh.eq (near_zero w)))

end Pair
end
end QS.ClockCurve.Curve.PhaseTest
