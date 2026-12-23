module

public import QS.Proofs.AlgIsolatedLayers
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Particular pressure orbit, with the extra Fourier input slots retained.
In scaled coordinates the two leading layers suffice. In the pressure
identity the constant term of the second layer cancels against the
radial error from the first layer. -/

@[expose] public section

namespace QS.Spin.Particular

open ActiveClock ActiveClock.Polar IndependentClock IndependentClock.Shell
  IndependentClock.Pole.Formula Cert Packed Conic20

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F] [CharZero F]
  {j : Orbit F} {v y : ℕ → F} {i : ℕ}

structure Frame (j : Orbit F) (v y : ℕ → F) : Prop where
  ids : Identities v
  reg : Regular j.chart j.c y
  agree : ∀ l ∈ Conic20.quad, y l = point j.c v l
  xn : y 1 ^ 2 * y 2 = j.N
  xx : y 4 = j.chart.x
  xu : y 5 = j.chart.u
  xt : y 12 = 1
  xa : y 40 = j.chart.a
  xb : y 41 = j.chart.b
  xs : y 42 = j.chart.s
  xl : y 44 = j.L
  xh : y 45 = j.H

namespace Frame

variable (h : Frame j v y)
include h

omit [CharZero F] in
theorem lesser {is : List ℕ} (a : ∀ l ∈ is, l ∈ Conic20.quad) :
    ∀ l ∈ is, y l = point j.c v l := fun l hl => h.agree l (a l hl)

omit [CharZero F] in
theorem identityL :
    ∃ k, Form j.chart 0 k ∧ 24*j.L =
      12*j.radial + j.c*val y (leading (lower L 1) 1) + j.c^2*k := by
  obtain ⟨k,hk,e⟩ := h.reg.layers (d := 1) (h.lesser (is := ratesState) (by decide))
    h.ids.guard radial_ok
  refine ⟨k,hk,?_⟩
  rw [top radial_ok,h.ids.rad,← show y 44 = j.c^(1+1)*v 44 from h.agree 44 (by decide),h.xl] at e
  norm_num [value,Shell.radial,add,mul,x,p,a,h.xx,h.xu,h.xa] at e
  unfold Orbit.radial
  linear_combination e

omit [CharZero F] in
theorem identityH :
    ∃ k, Form j.chart 0 k ∧ 576*j.H =
      288*Spin.angular j.chart.x j.chart.u j.chart.a j.chart.b j.chart.s +
      j.c*val y (leading (lower fullB 2) 2) + j.c^2*k := by
  obtain ⟨k,hk,e⟩ := h.reg.layers (d := 2) (h.lesser Identities.rates_quad)
    h.ids.guard spin_ok
  refine ⟨k,hk,?_⟩
  rw [top spin_ok,h.ids.spin,← show y 45 = j.c^(2+1)*v 45 from h.agree 45 (by decide),h.xh] at e
  norm_num [value,Shell.angular,add,mul,x,p,a,b,s,t,h.xx,h.xu,h.xa,h.xb,h.xs,h.xt] at e
  unfold Spin.angular
  linear_combination e

variable (q : Weight j.chart i)
include q

theorem boundL : Form j.chart i j.L := by
  obtain ⟨k,hk,e⟩ := h.identityL
  have hc := j.cis q.z
  apply Form.unscale 24
  rw [e]
  have hr : Form j.chart 2 j.radial :=
    ((Form.x.mul .u).add (.mul .x .a)).add (((Form.num 4).mul .u).mul .a)
  exact ((((Form.num 12).mul hr).mono q.hi).add
    (hc.mul (val0 h.reg.mem _))).add (((hc.pow 2).mul hk).mono (by omega))

theorem boundH : Form j.chart i j.H := by
  obtain ⟨k,hk,e⟩ := h.identityH
  have hc := j.cis q.z
  have hi := q.hi
  have hr : Form j.chart i (Spin.angular j.chart.x j.chart.u j.chart.a j.chart.b j.chart.s) := by
    unfold Spin.angular
    repeat' first | apply Form.add | apply Form.sub
    all_goals apply Form.mono
    all_goals
      repeat' first
      | exact Form.x | exact Form.u | exact Form.a | exact q.b | exact q.s
      | apply Form.mul | apply Form.pow | apply Form.neg | apply Form.num | omega
  apply Form.unscale 576
  rw [e]
  exact ((((Form.num 288).mul hr).mono (by omega)).add
    (hc.mul (val0 h.reg.mem _))).add (((hc.pow 2).mul hk).mono (by omega))

theorem boundT : Form j.chart i (y 46) := by
  obtain ⟨k,hk,e⟩ := h.reg.layers (d := 2) (h.lesser (is := pivotState) (by decide))
    h.ids.guard tangent_ok
  rw [top tangent_ok,h.ids.tan,← show y 46 = j.c^(2+1)*v 46 from h.agree 46 (by decide)] at e
  have hc := j.cis q.z
  have hl := h.boundL q
  have hi := q.hi
  apply Form.unscale 24
  rw [show 24*y 46 = 24^(1:ℕ)*y 46 by rw [pow_one],e]
  refine Form.add (Form.add ?_ (hc.mul (val0 h.reg.mem _))) (((hc.pow 2).mul hk).mono (by omega))
  norm_num [value,tangent,add,mul,x,p,a,b,t,lab,h.xx,h.xu,h.xa,h.xb,h.xt,h.xl]
  refine ((Form.num 12).mul (show Form j.chart i _ from ?_)).mono (by omega)
  repeat' first | apply Form.add
  all_goals apply Form.mono
  all_goals
    repeat' first
    | exact Form.x | exact Form.u | exact Form.a | exact q.b | exact hl
    | apply Form.mul | apply Form.pow | apply Form.neg | apply Form.num | apply Form.add | omega

theorem degrees (l : ℕ) : Form j.chart (degree i l) (y l) := by
  by_cases hl : l ∈ [4,5,40,41,42,44,45,46]
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      norm_num [degree,
        h.xx,h.xu,h.xa,h.xb,h.xs,h.xl,h.xh]
    · exact .x
    · exact .u
    · exact .a
    · exact q.b
    · exact q.s
    · exact h.boundL q
    · exact h.boundH q
    exact h.boundT q
  simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hl
  simp only [degree,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,↓reduceIte,add_zero,mul_zero]
  exact h.reg.mem _

omit h in
omit [CharZero F] in
private theorem small (l b : ℕ) (g : 2 ≤ l+2*b) : i ≤ l+i*b := by
  have := q.lo
  have := q.hi
  rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> omega

theorem radial : Orbit.Radial j i := by
  obtain ⟨k,hk,e⟩ := h.identityL
  have hn := keep (h.degrees q) h.xt radial_check (small q)
  norm_num [value,radialNext,n,h.xn] at hn
  refine ⟨(val y (leading (lower L 1) 1) - 36*j.N + j.c*k)*j.N⁻¹/12,
    ((hn.add ((j.cis q.z).mul hk)).mul j.invN).div _,?_⟩
  rw [show j.chart.z = j.c*j.N from rfl,show j.c*j.N*((val y (leading (lower L 1) 1) - 36*j.N + j.c*k)*j.N⁻¹/12) =
    j.c*(val y (leading (lower L 1) 1) - 36*j.N + j.c*k)/12 by
      rw [← mul_div_assoc,mul_assoc j.c,mul_comm _ j.N⁻¹,mul_inv_cancel_left₀ j.hN]]
  linear_combination e/12

theorem angular : Orbit.Angular j i := by
  obtain ⟨k,hk,e⟩ := h.identityH
  have hn := keep (h.degrees q) h.xt angular_check (small q)
  norm_num [value,angularNext,n,h.xn] at hn
  refine ⟨(val y (leading (lower fullB 2) 2) + 2880*j.N + j.c*k)*j.N⁻¹/288,
    ((hn.add ((j.cis q.z).mul hk)).mul j.invN).div _,?_⟩
  rw [show j.chart.z = j.c*j.N from rfl,show j.c*j.N*((val y (leading (lower fullB 2) 2) + 2880*j.N + j.c*k)*j.N⁻¹/288) =
    j.c*(val y (leading (lower fullB 2) 2) + 2880*j.N + j.c*k)/288 by
      rw [← mul_div_assoc,mul_assoc j.c,mul_comm _ j.N⁻¹,mul_inv_cancel_left₀ j.hN]]
  linear_combination e/288

theorem principal : Form j.chart (i+1) (val y (leading (lower pressure 3) 4) -
    y 1^2 * (3456*(16*j.chart.b - Spin.quad j.chart.x j.chart.u j.chart.a)
      + 428544*(2*j.L-j.radial))) := by
  have lo := q.lo
  have hi := q.hi
  have hn := keep (k := i+1) (h.degrees q) h.xt pressure_check.1
    (by intro l b hb; rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> omega)
  convert hn using 1
  norm_num [value,pressureTop,offset,Shell.radial,add,mul,x,p,a,b,h.xx,h.xu,h.xa,h.xb,h.xl,
    Spin.quad,Orbit.radial]
  left; ring

theorem pressureRow : Orbit.Pressure j i := by
  obtain ⟨k,hk,e⟩ := h.reg.layers (d := 3) h.agree h.ids.guard pressure_ok
  have hz : Gives v pressure (0*v 43) := (show Gives v fullM 0 from fun _ =>
    h.ids.row).mul (Packed.var v 43)
  rw [hz (pressure_ok.ok 0 (by decide)),zero_mul,mul_zero,mul_zero] at e
  have lo := q.lo
  have hi := q.hi
  have hn := keep (k := 1) (h.degrees q) h.xt pressure_check.2
    (by intro l b hb; rcases (show i = 1 ∨ i = 2 by omega) with rfl|rfl <;> omega)
  norm_num [value,pressureNext,mul,n,h.xn] at hn
  obtain ⟨t,ht,et⟩ := h.radial q
  have hc := j.cis q.z
  have hr := ((h.principal q).add (hc.mul hn)).add (((hc.pow 2).mul hk).mono
    (show i+1 ≤ i*2+0 by omega))
  have hs := ((((h.reg.mem 1).pow 2).mul (Form.num 428544)).mul (q.z.mul ht)).mono
    (show i+1 ≤ 0*2+0+(i+i) by omega)
  have he : y 0 * y 1 = 1 := by
    rw [h.agree 0 (by decide),h.agree 1 (by decide)]
    change j.c^0*v 0*(j.c^0*v 1) = 1
    rw [pow_zero,one_mul,one_mul,h.ids.curv]
  have hg : Form j.chart (i+1)
      (y 1^2 * (3456*(16*j.chart.b - Spin.quad j.chart.x j.chart.u j.chart.a))) := by
    convert (hr.add hs).neg using 1
    rw [show j.chart.z = j.c*j.N from rfl] at et ⊢
    linear_combination -e - y 1^2*428544*et
  have result := ((h.reg.mem 0).pow 2).mul hg
  rw [← mul_assoc,← mul_pow,he,one_pow,one_mul] at result
  exact Form.unscale 3456 (result.mono (by omega))

end Frame
end
end QS.Spin.Particular
