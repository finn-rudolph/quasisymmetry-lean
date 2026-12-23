module

public import QS.Lib.IndependentClockExclusionRiccati
public import QS.Lib.IndependentClockExclusionBalance
public import QS.Lib.IndependentClockExclusionJets
public import QS.Lib.IndependentClockExclusionHighForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! The combined growth comparison. At positive maximum growth a of
x and P, provided the independent coefficient contributes less, the
spin growth is at most max(1,a). No leading-value extension is needed. -/

@[expose] public section

namespace QS.ClockExclusion.Site

open MomentField ActiveClock LaurentSeries TaylorField IntermediateField Weight

noncomputable section

variable (u : Site) {a b : ℚ}

def h := derivative ℂ u.Y / u.Y
def j := derivative ℂ (derivative ℂ u.Y) / u.Y

theorem rational (q : ℚ) : (q:Ser) ∈ u.F := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [← map_ratCast c q]
  exact C_mem _ _

theorem high_jets (hs : Scale u.o u.x u.P a) (hv : Higher u.o u.v (-a))
    (hy : u.Y ≠ 0) (he : u.o u.Y = -b) :
    OrdGe u.o u.h (-a) ∧ Higher u.o (u.h - (b:Ser)*u.P) (-a) ∧
      Higher u.o (u.j - ((b:Ser)+a)*u.P*u.h) (-(2*a)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have ha := neg_lt_zero.mpr hs.pos
  have hd := u.loss u.ym (.of_eq he) ha.le hv.ge hs.speed
  refine ⟨(u.ho.ge_div hd hy).mono (by rw [he]; linarith),?_,?_⟩
  · have hg := u.principal u.ym (.of_eq he) ha hv hs.speed
    rw [Rat.cast_neg] at hg
    convert (divide u.ho hy hg).mono (show -a ≤ -b + -a - u.o u.Y by rw [he]; linarith) using 1
    unfold h
    field_simp
    ring
  · have hg := u.principal (u.regular _ u.ym) hd ha hv hs.speed
    rw [Rat.cast_add,Rat.cast_neg,Rat.cast_neg] at hg
    convert (divide u.ho hy hg).mono
      (show -(2*a) ≤ -b + -a + -a - u.o u.Y by rw [he]; linarith) using 1
    unfold h j
    ring

theorem high_forms (hs : Scale u.o u.x u.P a) (hv : Higher u.o u.v (-a))
    (hy : u.Y ≠ 0) (he : u.o u.Y = -b) (hr : Weight.Range a b) :
    Higher u.o (-4*u.x*(u.P+u.x) - 4*u.x*u.h - 16*(u.P+u.x)*u.h + 8*u.j +
      8*u.h^2 - 12*u.W) (-(2*a)) ∧
    Higher u.o (10*u.W + 5*u.x^2 + 13*u.x*u.h) (-(2*a)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have hc : ∀ i : ℤ, OrdGe u.o (i:Ser) 0 := fun i => u.bounded (intCast_mem u.F i)
  have hb := u.jet_bounds hs.pos.le hv.ge hs.speed hs.tilt (.of_eq he)
  have rows := u.data.four_rows
  have hq := check_sound u.ho hc hb hr q_remainder rows.1.q
  have hC := check_sound u.ho hc hb hr c_remainder rows.1.c
  have hh := hq.mul_ge u.ho (u.ho.ge_mul (u.bounded (ofNat_mem u.F 12)) (.of_eq he))
  change Higher u.o (highC.val u.jets) _ at hC
  change Higher u.o (highQ.val u.jets) _ at hq
  rw [highC_val,mul_comm (12 * u.jets 12)] at hC
  change Higher u.o (highQ.val u.jets * (12*u.Y) + _) _ at hC
  have hf := hC.sub u.ho (hh.mono (by push_cast; linarith))
  rw [add_sub_cancel_left] at hf
  have hk : u.jets 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
  have hn : u.jets 2 = u.n := jet_n _ _
  have hd : u.jets 13 = derivative ℂ u.Y := taylor_deriv _ _
  have hdd : u.jets 14 = derivative ℂ (derivative ℂ u.Y) := taylor_second _
  rw [highQ_val,hk,hn,hd,hdd] at hq
  rw [hk,hn,hd] at hf
  have hq' := divide u.ho (pow_ne_zero 2 hy) hq
  have hf' := divide u.ho (pow_ne_zero 3 hy) hf
  rw [u.ho.pow hy,he] at hq' hf'
  constructor
  · convert hq'.mono (show -(2*a) ≤ -(2*a + ((2:ℤ):ℚ)*b) - (↑(2:ℕ):ℚ)* -b by
      push_cast; linarith) using 1
    change _ = q _ _ u.x u.p u.Y _ _ / _
    unfold q h j W P
    field_simp [u.kn]
    ring
  · have ht : (-12:Ser) ≠ 0 := by norm_num
    apply Higher.cancel u.ho ht (u.unit (neg_mem (ofNat_mem _ 12)) ht)
    convert hf'.mono (show -(2*a) ≤ -(2*a + ((3:ℤ):ℚ)*b) - (↑(3:ℕ):ℚ)* -b by
      push_cast; linarith) using 1
    change _ = diff _ _ u.x u.Y _ / _
    unfold diff W h
    field_simp [u.kn]

theorem high_bound (hs : Scale u.o u.x u.P a) (hv : Higher u.o u.v (-a)) :
    OrdGe u.o u.Y (-(max 1 a)) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  by_contra hh
  have hy := mt Or.inl hh
  have hb := lt_of_not_ge (mt Or.inr hh)
  have hu := (u.spin_bound hs.pos.le hs.tilt hs.speed hv.ge).resolve_left hy
  have hr : Weight.Range a (-u.o u.Y) := ⟨hs.pos,by linarith [le_max_left 1 a],
    by linarith [le_max_right 1 a],by linarith⟩
  obtain ⟨hh,h₁,h₂⟩ := u.high_jets hs hv hy (neg_neg _).symm
  obtain ⟨hq,hc⟩ := u.high_forms hs hv hy (neg_neg _).symm hr
  exact balance u.ho (fun r hn => u.unit (u.rational r) hn) hs hr hh h₁ h₂
    (u.initial_x hs.pos hs.tilt hs.speed hv) hq hc

end
end QS.ClockExclusion.Site
