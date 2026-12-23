module

public import QS.Lib.IndependentClockDimensionFace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A moving projective point of the three candidate cones lies in
the chart indicated for its cone. Its parameter is transcendental
over the ground field. This handles intersections, the isotropic
points of the angular family and the coordinate hyperplanes. -/

@[expose] public section

namespace QS.IndependentClock.Shell

open Slice IntermediateField

variable {F : Type*} [Field F] (B : Type*) [Field B] [Algebra B F]

def V (y : ℕ → F) :=
  y 4 = 0 ∧ y 5 = 0 ∧ y 12 = 0 ∧ y 42^2+4 = 0 ∧ Transcendental B (y 41)

def A (y : ℕ → F) :=
  y 4 = 0 ∧ y 40 = 0 ∧ y 42+2*y 41 = 0 ∧
  (y 41+2*y 12)^2 = 2*(1+y 12^2) ∧ 1+y 12^2 ≠ 0 ∧ Transcendental B (y 41)

def I (y : ℕ → F) :=
  Transcendental B (y 5) ∧ ∃ j : F, j^2+1 = 0 ∧ y 12+j*y 5 = 0 ∧
    y 41-j*(y 40+2*y 5) = 0 ∧ (1+4*y 5)*y 40+y 5 = 0 ∧
    2*y 42-j*(y 5+y 40+4*y 5*y 40-4*y 40^2-8*y 5^2) = 0

def Curves (y : ℕ → F) :=
  (y 40 ≠ 0 ∧ V B (Slice.chart y 40)) ∨
  (y 5 ≠ 0 ∧ A B (Slice.chart y 5)) ∨
  (y 4 ≠ 0 ∧ I B (Slice.chart y 4))

def VerticalCone (y : ℕ → F) :=
  y 4 = 0 ∧ y 5 = 0 ∧ y 12 = 0 ∧ y 42^2+4*y 40^4 = 0

def AngularCone (y : ℕ → F) :=
  y 4 = 0 ∧ y 40 = 0 ∧ y 42+2*y 5*y 41 = 0 ∧
  (y 41+2*y 12)^2 = 2*(y 5^2+y 12^2)

def IsotropicCone (y : ℕ → F) :=
  ∃ j : F, j^2+1 = 0 ∧ y 12+j*y 5 = 0 ∧
    y 41-j*(y 40+2*y 5) = 0 ∧ (y 4+4*y 5)*y 40+y 4*y 5 = 0 ∧
    2*y 42-j*(y 4*y 5+y 4*y 40+4*y 5*y 40-4*y 40^2-8*y 5^2) = 0

def Free (y : ℕ → F) :=
  ¬∀ i ∈ coords, IsAlgebraic B (y i)

variable {B} {y : ℕ → F}

namespace Free

variable (h : Free B y)
include h

theorem test (h₄ : y 4 ∈ algebraicClosure B F) (h₅ : y 5 ∈ algebraicClosure B F)
    (hᵥ : y 12 ∈ algebraicClosure B F) (hₐ : y 40 ∈ algebraicClosure B F)
    (hᵦ : y 41 ∈ algebraicClosure B F) (hₛ : y 42 ∈ algebraicClosure B F) : False := by
  apply h
  intro i hi
  rw [← mem_algebraicClosure_iff]
  simp only [coords,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem chart_free (h₁ : ∃ i ∈ weights, y i = 1) {j : ℕ} (hn : y j ≠ 0) :
    Free B (chart y j) := by
  obtain ⟨i,hi,he⟩ := h₁
  intro ha
  have hm : ∀ i ∈ weights, i ∈ coords ∧ i ≠ 42 := by decide +kernel
  have hh := ha i (hm i hi).1
  rw [chart,ite_eq_right (hm i hi).2,pow_one,he,mul_one] at hh
  apply h
  intro k hk
  have hz := ha k hk
  unfold chart at hz
  rw [inv_pow] at hz
  have hw := ((IsAlgebraic.inv_iff.mp hh).pow (if k = 42 then 2 else 1)).mul hz
  rw [mul_inv_cancel_left₀ (pow_ne_zero _ hn)] at hw
  exact hw

omit h in
private theorem root {z : F} (hz : z^2 ∈ algebraicClosure B F) :
    z ∈ algebraicClosure B F :=
  mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow (by decide : 0 < 2)
    (mem_algebraicClosure_iff.mp hz))

theorem vertical (h₁ : ∃ i ∈ weights, y i = 1) (v : VerticalCone y) :
    y 40 ≠ 0 ∧ V B (chart y 40) := by
  obtain ⟨hx,hu,hv,hs⟩ := v
  have hn : y 40 ≠ 0 := by
    intro hz
    have hb : y 41 = 1 := by simpa [weights,hx,hu,hv,hz] using h₁
    exact h.test (by simp [hx]) (by simp [hu]) (by simp [hv]) (by simp [hz])
      (by simp [hb]) (root (by rw [eq_neg_of_add_eq_zero_left hs];simp [hz]))
  let z := chart y 40
  have ht : Free B z := h.chart_free h₁ hn
  have hx' : z 4 = 0 := by simp [z,chart,hx]
  have hu' : z 5 = 0 := by simp [z,chart,hu]
  have hv' : z 12 = 0 := by simp [z,chart,hv]
  have hs' : z 42^2+4 = 0 := by
    simp only [z,chart,ite_true,mul_pow,eq_neg_of_add_eq_zero_left hs,
      ← pow_mul,show 2*2 = (4:ℕ) by decide]
    rw [mul_neg,mul_left_comm,← mul_pow,inv_mul_cancel₀ hn]
    ring
  refine ⟨hn,hx',hu',hv',hs',?_⟩
  intro hb
  apply ht.test (by rw [hx'];simp) (by rw [hu'];simp) (by rw [hv'];simp)
    (by simp [z,chart,hn]) (mem_algebraicClosure_iff.mpr hb)
  apply root
  rw [eq_neg_of_add_eq_zero_left hs']
  exact neg_mem (ofNat_mem _ 4)

variable [CharZero F]

omit h in
private theorem complete {b v u : F} (hb : b ∈ algebraicClosure B F)
    (hu : u ∈ algebraicClosure B F) (he : (b+2*v)^2 = 2*(u^2+v^2)) :
    v ∈ algebraicClosure B F := by
  have hh : (b+v)^2 = u^2+b^2/2 := by linear_combination he/2
  have hc : b+v ∈ algebraicClosure B F :=
    root (hh.symm ▸ add_mem (pow_mem hu 2) (div_mem (pow_mem hb 2) (ofNat_mem _ 2)))
  simpa using sub_mem hc hb

theorem angular (h₁ : ∃ i ∈ weights, y i = 1) (q : AngularCone y) :
    y 5 ≠ 0 ∧ A B (chart y 5) := by
  obtain ⟨hx,ha,hs,hq⟩ := q
  let E := algebraicClosure B F
  have hn : y 5 ≠ 0 := by
    intro hz
    have hb : y 41 ∈ E := by
      have h₀ : y 12 = 1 ∨ y 41 = 1 := by simpa [weights,hx,ha,hz] using h₁
      rcases h₀ with h₀|h₀
      · have ht : y 41+2*y 12 ∈ E := by
          apply root
          rw [hq,h₀,hz];norm_num
        simpa [h₀] using sub_mem ht (show 2*y 12 ∈ E by rw [h₀,mul_one];exact ofNat_mem _ 2)
      rw [h₀];exact one_mem _
    apply h.test (by simp [hx]) (by simp [hz]) (complete hb (by simp [hz]) hq)
      (by simp [ha]) hb
    rw [eq_neg_of_add_eq_zero_left hs];simp [hz]
  let z := chart y 5
  have ht : Free B z := h.chart_free h₁ hn
  have hx' : z 4 = 0 := by simp [z,chart,hx]
  have ha' : z 40 = 0 := by simp [z,chart,ha]
  have hu' : z 5 = 1 := by simp [z,chart,hn]
  have hs' : z 42+2*z 41 = 0 := by
    norm_num [z,chart]
    linear_combination (y 5)⁻¹^2*hs - 2*(y 5)⁻¹*y 41*(inv_mul_cancel₀ hn)
  have hq' : (z 41+2*z 12)^2 = 2*(1+z 12^2) := by
    norm_num [z,chart]
    linear_combination (y 5)⁻¹^2*hq + 2*((y 5)⁻¹*y 5+1)*(inv_mul_cancel₀ hn)
  have hb : Transcendental B (z 41) := by
    intro hw
    have hw' := mem_algebraicClosure_iff.mpr hw
    have hv' : z 12 ∈ E := complete (u := 1) hw' (one_mem _) (by simpa using hq')
    apply ht.test (by simp [hx']) (by simp [hu']) hv' (by simp [ha']) hw'
    rw [eq_neg_of_add_eq_zero_left hs']
    exact neg_mem (mul_mem (ofNat_mem _ 2) hw')
  refine ⟨hn,hx',ha',hs',hq',?_,hb⟩
  intro hz
  rw [hz,mul_zero] at hq'
  have hv : z 12 ∈ E := root (by rw [eq_neg_of_add_eq_zero_right hz];simp)
  apply hb
  rw [eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp hq')]
  exact mem_algebraicClosure_iff.mp (neg_mem (mul_mem (ofNat_mem _ 2) hv))

theorem point {j : F} (hj : j^2+1 = 0)
    (hv : y 12+j*y 5 = 0) (hb : y 41-j*(y 40+2*y 5) = 0)
    (hs : 2*y 42-j*(y 4*y 5+y 4*y 40+4*y 5*y 40-4*y 40^2-8*y 5^2) = 0)
    (hx : y 4 ∈ algebraicClosure B F) (hu : y 5 ∈ algebraicClosure B F)
    (ha : y 40 ∈ algebraicClosure B F) : False := by
  let E := algebraicClosure B F
  have hj' : j ∈ E := root (by rw [eq_neg_of_add_eq_zero_left hj];simp)
  have hv' : y 12 ∈ E := by rw [eq_neg_of_add_eq_zero_left hv];exact neg_mem (mul_mem hj' hu)
  have hb' : y 41 ∈ E := by
    rw [sub_eq_zero.mp hb];exact mul_mem hj' (add_mem ha (mul_mem (ofNat_mem _ 2) hu))
  apply h.test hx hu hv' ha hb'
  have h₂ : (2:F) ≠ 0 := by norm_num
  rw [← inv_mul_cancel_left₀ h₂ (y 42),sub_eq_zero.mp hs]
  repeat' first | assumption | apply E.add_mem | apply E.sub_mem | apply E.mul_mem |
    apply E.inv_mem | apply ofNat_mem | apply pow_mem

theorem isotropic (h₁ : ∃ i ∈ weights, y i = 1) (q : IsotropicCone y) :
    y 4 ≠ 0 ∧ I B (chart y 4) := by
  obtain ⟨j,hj,hv,hb,ha,hs⟩ := q
  let E := algebraicClosure B F
  have hj' : j ∈ E := root (by rw [eq_neg_of_add_eq_zero_left hj];simp)
  have h₄ : (4:F) ≠ 0 := by norm_num
  have hn : y 4 ≠ 0 := by
    intro hz
    rw [hz,zero_add,zero_mul,add_zero] at ha
    have hz' : y 4 ∈ E := hz.symm ▸ zero_mem _
    rcases mul_eq_zero.mp ha with h₅|h₀
    · have hu := (mul_eq_zero.mp h₅).resolve_left h₄
      apply h.point hj hv hb hs hz' (hu.symm ▸ zero_mem _)
      rw [hu,mul_zero,add_zero] at hb
      rw [hu,mul_zero,add_zero] at hv
      have hi : y 40 = 1 ∨ y 41 = 1 := by simpa [weights,hz,hu,hv] using h₁
      rcases hi with hi|hi
      · rw [hi];exact one_mem _
      have he : y 40 = j⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        exact (sub_eq_zero.mp hb).symm.trans hi
      rw [he];exact inv_mem hj'
    apply h.point hj hv hb hs hz' _ (h₀.symm ▸ zero_mem _)
    rw [h₀,zero_add] at hb
    have hi : y 5 = 1 ∨ y 12 = 1 ∨ y 41 = 1 := by simpa [weights,hz,h₀] using h₁
    rcases hi with hi|hi|hi
    · rw [hi];exact one_mem _
    · have he : y 5 = (-j)⁻¹ := by
        apply eq_inv_of_mul_eq_one_right
        rw [neg_mul,← eq_neg_of_add_eq_zero_left hv,hi]
      rw [he];exact inv_mem (neg_mem hj')
    have he : y 5 = (j*2)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      rw [mul_assoc,← sub_eq_zero.mp hb,hi]
    rw [he];exact inv_mem (mul_mem hj' (ofNat_mem _ 2))
  let z := chart y 4
  have ht : Free B z := h.chart_free h₁ hn
  have hx' : z 4 = 1 := by simp [z,chart,hn]
  have hv' : z 12+j*z 5 = 0 := by
    norm_num [z,chart];linear_combination (y 4)⁻¹*hv
  have hb' : z 41-j*(z 40+2*z 5) = 0 := by
    norm_num [z,chart];linear_combination (y 4)⁻¹*hb
  have ha' : (1+4*z 5)*z 40+z 5 = 0 := by
    norm_num [z,chart]
    linear_combination (y 4)⁻¹^2*ha - (y 4)⁻¹*(y 40+y 5)*(inv_mul_cancel₀ hn)
  have hs' : 2*z 42-j*(z 5+z 40+4*z 5*z 40-4*z 40^2-8*z 5^2) = 0 := by
    norm_num [z,chart]
    linear_combination (y 4)⁻¹^2*hs + j*(y 4)⁻¹*(y 40+y 5)*(inv_mul_cancel₀ hn)
  refine ⟨hn,?_,j,hj,hv',hb',ha',hs'⟩
  intro hu
  have hu' := mem_algebraicClosure_iff.mpr hu
  apply ht.point hj hv' hb' (by rw [hx',one_mul,one_mul];exact hs') (by simp [hx']) hu'
  have he : 1+4*z 5 ≠ 0 := by
    intro he
    rw [he,zero_mul,zero_add] at ha'
    rw [ha',mul_zero,add_zero] at he
    exact one_ne_zero he
  rw [← inv_mul_cancel_left₀ he (z 40),eq_neg_of_add_eq_zero_left ha']
  exact mul_mem (inv_mem (add_mem (one_mem _) (mul_mem (ofNat_mem _ 4) hu'))) (neg_mem hu')

end Free
end QS.IndependentClock.Shell
