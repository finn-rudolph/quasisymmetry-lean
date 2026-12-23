module

public import QS.Lib.ClockCurveBranchApprox
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Once X₂ is fixed, propagate common rational approximations by
linearization. The two unknowns are x and hY. In the Riccati equation
the spin error is multiplied by 1/(hK), of order one. In the identity
for G the velocity error comes with h². -/

@[expose] public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

noncomputable section

def Bound (u : Curve) (n : ℕ) (x : Ser) : Prop :=
  ∀ w : EndPlace u, w.o u.z = -1 → OrdGe w.o x n

variable {u : Curve} {n : ℕ} {a b x y : Ser} {r : ℂ}

theorem Bound.add (hx : Bound u n x) (hy : Bound u n y) : Bound u n (x+y) :=
  fun w hw => w.law.ge_add (hx w hw) (hy w hw)

theorem Bound.sub (hx : Bound u n x) (hy : Bound u n y) : Bound u n (x-y) :=
  fun w hw => w.law.ge_sub (hx w hw) (hy w hw)

theorem Bound.mul (hx : Bound u 0 x) (hy : Bound u 1 y) : Bound u 1 (x*y) := by
  intro w hw
  simpa only [Nat.cast_zero,zero_add] using w.law.ge_mul (hx w hw) (hy w hw)

theorem Bound.const (u : Curve) (a : ℂ) : Bound u 0 (c a) :=
  fun w _ => by rw [Nat.cast_zero]; exact w.mem.mp (w.const a)

theorem Bound.reg (hx : Bound u 1 x) : Bound u 0 x := by
  intro w hw
  rw [Nat.cast_zero]
  exact (Higher.of_ge (hx w hw) (by norm_num : (0:ℚ) < (↑(1:ℕ):ℚ))).ge

theorem Beyond.bound (hx : Beyond u n x) (hn : 2 ≤ n) : Bound u 1 x :=
  fun w hw => (hx.mono (by omega : 1 ≤ n) w hw).ge

theorem Beyond.gain (hx : Beyond u n x) (hy : Bound u 1 y) : Beyond u (n+1) (x*y) := by
  intro w hw
  simpa only [Nat.cast_succ,Nat.cast_one,Nat.cast_zero,zero_add] using (hx w hw).mul_ge w.law (hy w hw)

theorem Beyond.cancel {a' : ℂ} (hx : Beyond u n (c a'*x)) (ha : a' ≠ (0:ℂ)) : Beyond u n x := by
  simpa only [← mul_assoc,← map_mul,inv_mul_cancel₀ ha,map_one,one_mul] using hx.smul a'⁻¹

structure Data (u : Curve) (r : ℂ) : Prop where
  nr : r ≠ 0
  ng : u.g ≠ 0
  K : u.K ∈ rational u
  G : u.G ∈ rational u
  kh : ∀ w : EndPlace u, w.o u.z = -1 → w.o u.k = -1
  xt : Bound u 1 (u.x-c (rate u))
  yt : Bound u 1 (u.Y*clock u r-c (u.g/u.n))

def Approx (u : Curve) (r : ℂ) (n : ℕ) : Prop :=
  (∃ a ∈ rational u, Beyond u n (u.x-a)) ∧
  (∃ b ∈ rational u, Beyond u n (u.Y*clock u r-b))

namespace Data

variable (h : Data u r)
include h

theorem ratP : u.P ∈ rational u := by
  have he := div_mem (rational_D h.K)
    (mul_mem (ofNat_mem (rational u) 2) h.K)
  rw [u.DK, mul_div_cancel_left₀ _ (mul_ne_zero two_ne u.nK)] at he
  exact he

theorem spin_factor : Bound u 1 (clock u r*u.K)⁻¹ := by
  intro w hw
  right
  have hn := clock_ne u h.nr
  rw [w.law.inv (mul_ne_zero hn u.nK),w.law.mul _ _ hn u.nK,
    clock_ord hw h.nr,Curve.K,w.law.pow u.nk,h.kh w hw]
  norm_num

theorem p_reg : Bound u 0 u.p := by
  have hx : Bound u 0 u.x := by
    simpa only [sub_add_cancel] using h.xt.reg.add (Bound.const u (rate u))
  rw [u.pn]
  refine Bound.add ?_ hx
  intro w hw
  rw [Nat.cast_zero]
  exact w.P_mem

theorem spin_next (hn : 2 ≤ n) (ha : a ∈ rational u) (hx : Beyond u n (u.x-a))
    (hb : b ∈ rational u) (hy : Beyond u n (u.Y*clock u r-b)) :
    ∃ b ∈ rational u, Beyond u (n+1) (u.Y*clock u r-b) := by
  let v := u.g/u.n
  let R := (u.G-(u.P+a)^2)*clock u r^2 - b^2
  have hR : R ∈ rational u := sub_mem (mul_mem
    (sub_mem h.G (pow_mem (add_mem h.ratP ha) _)) (pow_mem (clock_mem u r) _)) (pow_mem hb _)
  have hc : Bound u 1 (clock u r) :=
    fun _ hw => Or.inr (by rw [clock_ord hw h.nr,Nat.cast_one])
  have hp : Bound u 0 (u.p+(u.P+a)) := by
    apply h.p_reg.add
    convert h.p_reg.sub (hx.bound hn).reg using 1
    rw [u.pn];ring
  have hv : Bound u 1 (u.Y*clock u r+b-c (2*v)) := by
    convert (h.yt.add h.yt).sub (hy.bound hn) using 1
    rw [map_mul,map_ofNat]
    unfold v
    ring
  have hh : Beyond u (n+1) (c (2*v)*(u.Y*clock u r-b)-R) := by
    convert ((hy.gain hv).add (hx.gain (hp.mul (hc.reg.mul hc)))).smul (-1) using 1
    rw [map_neg,map_one]
    unfold R Curve.G
    rw [u.pn]
    ring
  have hr : Beyond u n R := by
    simpa only [sub_sub_cancel] using (hy.smul (2*v)).sub (hh.mono (Nat.le_succ n))
  obtain ⟨d,hd⟩ := hr.coeff h.nr hR
  have hm := mul_ne_zero two_ne_zero (div_ne_zero h.ng u.nn)
  refine ⟨b+c (d/(2*v))*clock u r^(n+1),
    add_mem hb (mul_mem (C_mem _ _) (pow_mem (clock_mem u r) _)),?_⟩
  apply Beyond.cancel (a' := 2*v) _ hm
  convert hh.add hd using 1
  rw [mul_sub,mul_add,← mul_assoc (c (2*v)) (c _),← map_mul,mul_div_cancel₀ _ hm]
  ring

theorem tilt_next (hn : 2 ≤ n) (ha : a ∈ rational u) (hx : Beyond u n (u.x-a))
    (hb : b ∈ rational u) (hy : Beyond u n (u.Y*clock u r-b)) :
    ∃ a ∈ rational u, Beyond u (n+1) (u.x-a) := by
  let R := a^2 + c u.n^2 * (1-u.K⁻¹^2) + 2*c u.n*b*(clock u r*u.K)⁻¹ - derivative ℂ a
  have hR : R ∈ rational u := sub_mem (add_mem (add_mem (pow_mem ha _)
    (mul_mem (pow_mem (C_mem _ _) _) (sub_mem (one_mem _) (pow_mem (inv_mem h.K) _))))
    (mul_mem (mul_mem (mul_mem (ofNat_mem _ 2) (C_mem _ _)) hb)
      (inv_mem (mul_mem (clock_mem u r) h.K)))) (rational_D ha)
  have ht : Bound u 1 (u.x+a-c (2*rate u)) := by
    convert (h.xt.add h.xt).sub (hx.bound hn) using 1
    rw [map_mul,map_ofNat];ring
  have he : Beyond u (n+1)
      (derivative ℂ (u.x-a)-c (2*rate u)*(u.x-a)-R) := by
    convert (hx.gain ht).add ((hy.gain h.spin_factor).smul (2*u.n)) using 1
    unfold R
    rw [map_sub,u.Dx,map_mul c 2 u.n,map_ofNat]
    have hn' := clock_ne u h.nr
    have hk := u.nK
    field_simp
    ring
  obtain ⟨d,hd⟩ := hx.solve (sub_mem u.state.2.2.2.1 (rational_E ha)) hn h.nr hR he
  refine ⟨a+c d*clock u r^(n+1),add_mem ha (mul_mem (C_mem _ _) (pow_mem (clock_mem u r) _)),?_⟩
  rwa [sub_sub] at hd

theorem advance (hn : 2 ≤ n) (h₀ : Approx u r n) : Approx u r (n+1) := by
  obtain ⟨⟨a,ha,hx⟩,b,hb,hy⟩ := h₀
  exact ⟨h.tilt_next hn ha hx hb hy,h.spin_next hn ha hx hb hy⟩

theorem rational_A (h₀ : Approx u r 2) : u.A ∈ rational u := by
  have hall (j : ℕ) : Approx u r (j+2) := by
    induction j with
    | zero => exact h₀
    | succ j ih => exact h.advance (by omega : 2 ≤ j+2) ih
  have hx : u.x ∈ rational u := by
    apply descend u.state.2.2.2.1
    intro n
    obtain ⟨a,ha,hx⟩ := (hall n).1
    exact ⟨a,ha,hx.mono (by omega)⟩
  exact div_mem (mul_mem h.K hx) (C_mem _ _)

end Data
end
end QS.ClockCurve.Curve.Branch
