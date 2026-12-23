module

public import QS.Lib.ParticularAlgDecompose
public import QS.Lib.ParticularAlgEstimate
public import QS.Lib.ParticularAlgMatching
import Mathlib.Tactic.Ring

/-! Substitute the angular and radial derivatives in the grouped
pressure row and bound both remainders. -/

@[expose] public section

namespace QS.ParticularAlg.Joint

open Cert RowLift Symbols Tilt TaylorField LaurentSeries

noncomputable section

abbrev D := (derivative ℂ : Germ →ₗ[ℂ] Germ)

def radial (p T : Germ) := p*D p + T*D T
def spin (p T : Germ) := p*D T - T*D p

def rawSlots : List ℕ := [0,1,2,3,4,5,6,12,13,19,20,21,22,25,26,27,28,29,30,31,32,33,34,35,36,37,38]

def tailSlots : List ℕ := [1,2,3,4,5,6,9,10,11,12,13,16,17,23,26,27,35,37]

theorem raw_support : suppOk rawSlots 39 (orAll smallRaw) = true := by decide +kernel
theorem tail_support : suppOk tailSlots 39 (orAll tailF.poly) = true := by decide +kernel

structure Data (v : ValuationSubring Germ) (k n p T x j Z P U R S A B C : Germ) : Prop where
  pole : Pole k x v
  freq : n ∈ alg k
  g : norm p T ∈ alg k
  nz : norm p T ≠ 0
  component : Est v.valuation p x 1 T (-j)
  dp : Est v.valuation p x 2 (D p) Z
  dt : Est v.valuation p x 2 (D T) P
  ddt : Est v.valuation p x 3 (D (D T)) U
  rad : Est v.valuation p x 1 (radial p T) R
  drad : Est v.valuation p x 2 (D (radial p T)) S
  ang : Est v.valuation p x 1 (spin p T) A
  dang : Est v.valuation p x 2 (D (spin p T)) B
  ddang : Est v.valuation p x 3 (D (D (spin p T))) C

def edge (k g j Z P U R S C : Germ) :=
  -192*(-j)*R + 144*(-j)*S - 48*R*P - 48*g*U - 24*C +
    k^2*(48*(-j) + 48*Z*(-j) + 12*P - 6*U)

namespace Data

variable {v : ValuationSubring Germ} {k n p T x j Z P U R S A B C : Germ}
  (h : Data v k n p T x j Z P U R S A B C) (c : ℕ → ℂ)

include h

theorem speed : Bound v.valuation p x 4 ((D p)^2+(D T)^2) := by
  have he : (D p)^2+(D T)^2 = ((radial p T)^2 + (spin p T)^2)/norm p T := by
    apply (eq_div_iff h.nz).mpr
    unfold radial spin Tilt.norm
    ring
  rw [he]
  exact Bound.even (n := 2) (((h.rad.sq.add h.ang.sq).div_const
    (h.pole.base (inv_mem h.g)).le).bound)

theorem raw : Bound v.valuation p x 5 (eval (initial c k n x p T) smallRaw) := by
  have hv (a : ℤ) := (h.pole.base (intCast_mem (alg k) a)).le
  have ht : Bound v.valuation p x 1 x := by simp [Bound, limit]
  apply Bound.eval h.component.size raw_bound raw_support hv
  intro i hi
  simp only [rawSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .const (h.pole.base (self_mem k)).le
  · exact .const (h.pole.base (inv_mem (self_mem k))).le
  · exact .const (h.pole.base h.freq).le
  · exact .const (h.pole.const (c 3)).le
  · exact ht
  · exact .even (n := 1) (by simp [initial, input])
  · exact .even (n := 2) h.dp.bound
  · exact .even (n := 1) h.component.bound
  · exact .even (n := 2) h.dt.bound
  all_goals
    simp only [wt, initial, input]
    exact .const (h.pole.const _).le

theorem tail : Bound v.valuation p x 5 (eval (collect (initial c k n x p T)) tailF.poly) := by
  have hv (a : ℤ) := (h.pole.base (intCast_mem (alg k) a)).le
  have ht : Bound v.valuation p x 1 x := by simp [Bound, limit]
  apply Bound.eval h.component.size tail_bound tail_support hv
  intro i hi
  simp only [tailSlots, List.mem_cons, List.mem_nil_iff, or_false] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact .const (h.pole.base (inv_mem (self_mem k))).le
  · exact .const (h.pole.base h.freq).le
  · exact .const (h.pole.const (c 3)).le
  · exact ht
  · exact .even (n := 1) (pow_one _).symm.le
  · exact .even (n := 2) h.dp.bound
  · simp only [collect, regroup, initial, input, Form.value, Form.sq, ← pow_two]
    exact .const (h.pole.base h.g).le
  · exact .even (n := 1) h.rad.bound
  · have he : collect (initial c k n x p T) 11 = D (radial p T) := by
      simp only [collect, regroup, initial, input, Form.value, Form.sq, D, radial, map_add,
        derivative_mul]
      ring
    rw [he]
    exact .even (n := 2) h.drad.bound
  · exact .even (n := 1) h.component.bound
  · exact .even (n := 2) h.dt.bound
  · exact .even (n := 1) h.ang.bound
  · have he : collect (initial c k n x p T) 17 = D (spin p T) := by
      simp only [collect, regroup, initial, input, Form.value, D, spin, map_sub, derivative_mul]
      ring
    rw [he]
    exact .even (n := 2) h.dang.bound
  · simp only [collect, regroup, initial, input, Form.value, Form.sq, ← pow_two]
    exact h.speed
  all_goals
    simp only [wt, collect, regroup, Form.value, initial, input]
    exact .const (h.pole.const _).le

theorem top : Est v.valuation p x 3 (leading (collect (initial c k n x p T)))
    (edge k (norm p T) j Z P U R S C) := by
  have h₀ := h.component.size
  have hk := Est.const h₀ (h.pole.base (self_mem k)).le
  have hg := Est.const h₀ (h.pole.base h.g).le
  have hp := Est.pole h₀
  have hr : collect (initial c k n x p T) 11 = D (radial p T) := by
    simp only [collect, regroup, initial, input, Form.value, Form.sq, D, radial, map_add,
      derivative_mul]
    ring
  have hj : collect (initial c k n x p T) 18 = D (D (spin p T)) := by
    simp only [collect, regroup, initial, input, Form.value, D, spin, map_sub, map_add,
      derivative_mul]
    ring
  rw [leading, hr, hj]
  have h₁ := (((Est.num h₀ 192).neg.mul hp).mul h.component).mul h.rad
  have h₂ := ((Est.num h₀ 144).mul h.component).mul h.drad
  have h₃ := ((Est.num h₀ 48).mul h.rad).mul h.dt
  have h₄ := ((Est.num h₀ 48).mul hg).mul h.ddt
  have h₅ := (Est.num h₀ 24).mul h.ddang
  have h₆ := ((Est.num h₀ 48).mul hp.sq).mul h.component
  have h₇ := ((Est.num h₀ 48).mul h.dp).mul h.component
  have h₈ := ((Est.num h₀ 12).mul hp).mul h.dt
  have h₉ := (Est.num h₀ 6).mul h.ddt
  have he := ((((h₁.add h₂).sub h₃).sub h₄).sub h₅).add
    (hk.sq.mul (((h₆.add h₇).add h₈).sub h₉))
  simp only [one_pow, mul_one] at he
  simp only [collect, regroup, initial, input, Form.value, Form.sq, ← pow_two]
  exact he

theorem test (he : eval (initial c k n x p T) angularRow = 0) :
    v.valuation (edge k (norm p T) j Z P U R S C) * v.valuation p ≤ v.valuation x := by
  have hr := (h.tail c).add (h.raw c)
  rw [Bound, limit] at hr
  norm_num at hr
  rw [mul_comm (v.valuation p ^ 2)] at hr
  have hr' := Est.drop (m := 2) h.component.size hr
  have ht := (h.top c).add hr'
  rw [decompose, add_assoc] at he
  rw [he, add_zero] at ht
  exact ht.vanish

end Data

end

end QS.ParticularAlg.Joint
