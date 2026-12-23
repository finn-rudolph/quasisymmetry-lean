module

public import QS.Lib.ClockUnitPlaceSlow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Riccati and the highest two faces force t*x to have value 0 or 1.
The zero value is enough to bound x even on a ramified branch. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

namespace Sample

variable (w : Sample u v) (hc : Face.Checks)

def drift (u : Curve) := c u.n^2*(1-u.K⁻¹^2)
def slope (u : Curve) := 2*c u.n/u.K

theorem ric (u : Curve) :
    derivative ℂ u.x = u.x^2 + drift u + u.Y*slope u := by
  rw [u.Dx,drift,slope]
  ring

include w in
theorem drift_reg : drift u ∈ v.reg := by
  have hh := (w.Kv.inv w.kn).reg
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _)
    (v.reg.sub_mem v.reg.one_mem (v.reg.pow_mem hh _))

theorem slope_at : At v (slope u) (2*u.n/w.k^2) := by
  simpa only [slope,map_mul,map_ofNat] using (At.fixed v (2*u.n)).div w.Kv w.kn

theorem slope_ne : 2*u.n/w.k^2 ≠ 0 :=
  div_ne_zero (mul_ne_zero two_ne_zero u.nn) w.kn

theorem p_at (hs : At v (s/w.t) μ) (hx : At v (u.x*s) a) : At v (u.p*s) a := by
  convert ((w.toChart.tk w.hk).mul hs).add hx using 1
  · have hn := w.nt
    rw [u.pn]
    field_simp
  · ring

theorem ric_at (hs : At v (s/w.t) μ) (ho : 0 < v.o s) (hn : s ≠ 0)
    (hx : At v (u.x*s) a) :
    At v (u.Y*s^2) ((a*μ-a^2)/(2*u.n/w.k^2)) := by
  have hd := w.toChart.step u.state.2.2.2.1 hx hs (d := 1) (by
    intro ha hm
    have hh := hx.unit ha
    have he := hh.2
    rw [v.law.mul _ _ (mul_ne_zero_iff.mp hh.1).1 hn,w.toChart.scale hs hn hm] at he
    rw [Chart.wt,show v.o u.x = -w.θ by linarith,neg_div,div_self w.pos.ne']
    norm_num)
  have hl := reg_scale w.drift_reg ((show v.small s from Or.inr ho).mul
    (v.mem.mpr (Or.inr ho.le)))
  have hh := At.div ((hd.sub (hx.pow 2)).sub hl) w.slope_at w.slope_ne
  rw [ric] at hh
  have ht := (w.slope_at.unit w.slope_ne).1
  convert hh using 1
  · field_simp
    ring
  · ring

include hc

theorem spin_limit (hx : At v (u.x*w.t) a) (ha : a = 0 ∨ a = 1)
    (hy : v.small (u.Y*w.t^2)) : u.Y*w.t ∈ v.reg := by
  by_contra h
  obtain ⟨hn,ho⟩ := pole h
  have hY := (mul_ne_zero_iff.mp hn).1
  rw [v.law.mul _ _ hY w.nt,w.ot] at ho
  have h₁ := ord_add hY (pow_ne_zero 2 w.nt) hy
  rw [v.law.pow w.nt,w.ot] at h₁
  norm_num at h₁
  let m := w.wt u.Y
  have hm : -v.o u.Y = m*w.θ := w.weight _
  have h₂ : w.θ < -v.o u.Y := by linarith
  have h₃ : -v.o u.Y < 2*w.θ := by linarith
  have hq := w.wide_spin hc hY h₂ h₃ hm hx (w.p_at w.tt hx)
  have hm' : 1 < m := lt_of_mul_lt_mul_right (by rw [one_mul,← hm]; exact h₂) w.pos.le
  have he : 16*m^2+8*m-20*m*(if a = 0 then 0 else 1:ℚ)-
      4*(if a = 0 then 0 else 1:ℚ)^2 = 0 := by
    rcases ha with rfl | rfl
    · simp only; exact_mod_cast hq
    · simp only [ite_eq_right one_ne_zero]; exact_mod_cast hq
  split at he <;> nlinarith

theorem slow (hx : At v (u.x*w.t) 0) : u.x ∈ v.reg ∧ v.small (u.Y*w.t) := by
  have hy : At v (u.Y*w.t^2) 0 := by
    simpa using w.ric_at w.tt (ord_pos w.nt w.st) w.nt hx
  have hb := w.spin_limit hc hx (Or.inl rfl) (At.zero.mp hy)
  have hx' : u.x ∈ v.reg := by
    by_contra h
    obtain ⟨hn,ho⟩ := pole h
    have hh := w.toChart.log u.state.2.2.2.1 hn
    have hs := v.reg.add_mem (v.reg.mul_mem w.drift_reg w.st.regular)
      (v.reg.mul_mem hb w.slope_at.reg)
    have hz : At v (w.t * derivative ℂ u.x / u.x) 0 := by
      convert hx.add (reg_scale hs (v.small_inv ho)) using 1
      · rw [ric]
        field_simp
        ring
      · ring
    have hpos : 0 < w.wt u.x := neg_pos.mpr (div_neg_of_neg_of_pos ho w.pos)
    exact Rat.cast_ne_zero.mpr hpos.ne' (hh.eq hz)
  refine ⟨hx',?_⟩
  have hd := w.toChart.tD u.state.2.2.2.1 hx'
  have hg := reg_scale (v.reg.add_mem (v.reg.pow_mem hx' 2) w.drift_reg) w.st
  have he := At.div (hd.sub hg) w.slope_at w.slope_ne
  have ht := (w.slope_at.unit w.slope_ne).1
  rw [ric] at he
  apply At.zero.mp
  convert he using 1
  · field_simp
    ring
  · ring

theorem fast (hx : ¬v.small (u.x*w.t)) :
    At v (u.x*w.t) 1 ∧ v.small (u.Y*w.t^2) := by
  have hn := (mul_ne_zero_iff.mp (ex_ne hx)).1
  have ho := small_of hx
  rw [v.law.mul _ _ hn w.nt,w.ot] at ho
  have h₁ : v.o w.t ≤ v.o u.x⁻¹ := by rw [v.law.inv hn,w.ot]; linarith
  have h₂ : 0 < v.o u.x⁻¹ := lt_of_lt_of_le (ord_pos w.nt w.st) h₁
  obtain ⟨μ,hμ⟩ := w.toChart.residue (div_mem (inv_mem u.state.2.2.2.1) w.tE) (div_reg w.nt h₁)
  have hs := at_self v hn
  let A := (1*μ-1^2)/(2*u.n/w.k^2)
  have hy : At v (u.Y*(u.x⁻¹)^2) A := w.ric_at hμ h₂ (inv_ne_zero hn) hs
  obtain ⟨hQ,hC⟩ := w.tilt hc (inv_ne_zero hn) h₂ hμ hs (w.p_at hμ hs) hy
  have he : 2*A*u.n*(w.k⁻¹)^2 = μ-1 := by
    have hk := w.nk
    have hu := u.nn
    unfold A
    field_simp
  have hA : A = 0 := by
    by_contra h
    have q := (mul_eq_zero.mp hQ).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ h))
    have c := (mul_eq_zero.mp hC).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ h))
    have hm : μ = 0 := by linear_combination (4*q-c-5*he)/31
    rw [hm] at he q
    have h1 : (1:ℂ) = 0 := by linear_combination 2*q+3*he
    exact one_ne_zero h1
  rw [hA, mul_zero,zero_mul,zero_mul] at he
  have hm := sub_eq_zero.mp he.symm
  rw [hm] at hμ
  have ht : At v (u.x*w.t) 1 := by
    convert hμ.inv one_ne_zero using 1
    · rw [inv_div,div_inv_eq_mul,mul_comm]
    · rw [inv_one]
  rw [hA] at hy
  refine ⟨ht,?_⟩
  have h' := (At.zero.mp hy).mul (ht.pow 2).reg
  convert h' using 1
  field_simp

end Sample

end

end QS.ClockCurve.Curve.UnitPlace
