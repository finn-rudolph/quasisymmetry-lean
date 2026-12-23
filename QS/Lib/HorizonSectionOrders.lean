module

public import QS.Lib.HorizonSectionSlots
import Mathlib.Tactic.Ring

/-! The two normal orders on a section in an arbitrary commutative
ring. In this file N, E and J already include the section ideal.
The essential inclusions are N² ≤ E ≤ N and EN ≤ J ≤ E. -/

@[expose] public section

namespace QS.IndependentClock.Horizon.Fiber

open Pole.Formula

noncomputable section

variable {R : Type*} [CommRing R]

structure Orders (X : ℕ → R) (v k Y t : R) (N E J : Ideal R) : Prop where
  ready : Ready X Y t
  units : ∀ n : ℕ, n ≠ 0 → IsUnit (n : R)
  eighth : 8*k = 1
  v_eq : X 12 = 25*v
  EN : E ≤ N
  JE : J ≤ E
  square : N*N ≤ E
  mixed : E*N ≤ J
  section_mem : t ∈ J
  hg : g v ∈ N
  ha : X 40+5 ∈ N
  hb : X 41+45*v ∈ N
  hs : X 42-2550*v ∈ N
  yn : Y ∈ N
  c : X 7 ∈ E
  w : X 8 ∈ E
  curvature : Y*X 9 ∈ E
  phase : Y*X 19 ∈ E

namespace Orders

variable {X : ℕ → R} {v k Y t : R} {N E J : Ideal R}
  (d : Orders X v k Y t N E J)
include d

private theorem slot_base (i : ℕ) (hi : i < 4) :
    slots X (sign v k) Y (i+1) ∈ N := by
  let π := Ideal.Quotient.mk N
  have hg : π (g v) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr d.hg
  have hj : π (sign v k) = -π v := by
    simp only [sign,map_mul,map_add,map_neg,map_one,map_pow,hg]
    ring
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    (slots_base π d.v_eq hj hg (Ideal.Quotient.eq_zero_iff_mem.mpr d.yn)
      (Ideal.Quotient.eq_zero_iff_mem.mpr d.ha) (Ideal.Quotient.eq_zero_iff_mem.mpr d.hb)
      (Ideal.Quotient.eq_zero_iff_mem.mpr d.hs) i hi)

private theorem small_mem {I : Ideal R} (he : E ≤ I)
    (hs : ∀ i < 4, slots X (sign v k) Y (i+1) ∈ I) :
    ∀ i ∈ small, slots X (sign v k) Y i ∈ I := by
  intro i hi
  simp only [small,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hs 0 (by decide)
  · exact hs 1 (by decide)
  · exact hs 2 (by decide)
  · exact hs 3 (by decide)
  · exact he d.c
  exact he d.w

private theorem all_mem : ∀ i ∈ allNormals, slots X (sign v k) Y i ∈ N := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|hi
  · exact d.yn
  exact d.small_mem d.EN d.slot_base i hi

private theorem cut {I L : Ideal R} (hj : J ≤ L) (he : E ≤ I) (hm : I*N ≤ L)
    (hs : ∀ i < 4, slots X (sign v k) Y (i+1) ∈ I) :
    Cut (Ideal.Quotient.mk L ∘ slots X (sign v k) Y) := by
  let π := Ideal.Quotient.mk L
  have kill {a : R} (ha : a ∈ J) : π a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hj ha)
  have he' {a b : R} (ha : a ∈ E) (hb : b ∈ N) : a*b ∈ J :=
    d.mixed (Ideal.mul_mem_mul ha hb)
  constructor
  · change π (sign v k)^2 = -1
    have hg : π (g v)^3 = 0 := by
      rw [← map_pow,pow_succ,pow_two]
      exact kill (he' (d.square (Ideal.mul_mem_mul d.hg d.hg)) d.hg)
    have hk : 8*π k = 1 := by simpa only [map_mul,map_one,map_ofNat] using congrArg π d.eighth
    simp only [sign,map_neg,map_mul,map_add,map_one,map_ofNat,map_pow,g] at hg ⊢
    exact sign_sq hk hg
  · intro i hi j hj'
    rw [Function.comp_apply,Function.comp_apply,← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      (hm (Ideal.mul_mem_mul (d.small_mem he hs i hi) (d.all_mem j hj')))
  · change π Y^3 = 0
    rw [← map_pow,pow_succ,pow_two]
    exact kill (he' (d.square (Ideal.mul_mem_mul d.yn d.yn)) d.yn)
  · change π Y^2 * π (X 9) = 0
    rw [← map_pow,← map_mul,pow_two,mul_right_comm]
    exact kill (he' d.curvature d.yn)
  · change π Y^2 * π (X 19) = 0
    rw [← map_pow,← map_mul,pow_two,mul_right_comm]
    exact kill (he' d.phase d.yn)

theorem number (L : Ideal R) (n : ℕ) (hn : n ≠ 0) : IsUnit (n : R ⧸ L) := by
  simpa only [map_natCast] using (d.units n hn).map (Ideal.Quotient.mk L)

variable {Δ : Derivation ℤ R R} (sys : System Δ X) (ht : Test.verify = true)
include sys ht

/-- All four deviations agree with the linear solution modulo E. Here c, W and the products Y/k,
a₁Y may be set to zero. -/
theorem first (i : ℕ) (hi : i < 4) : slots X (sign v k) Y (i+1) ∈ E := by
  let π := Ideal.Quotient.mk E
  have hc := d.cut d.JE d.EN d.square d.slot_base
  have hf : First (π ∘ slots X (sign v k) Y) := by
    constructor
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr d.c
    · exact Ideal.Quotient.eq_zero_iff_mem.mpr d.w
    · change π Y ^ 2 = 0
      rw [← map_pow,pow_two]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (d.square (Ideal.mul_mem_mul d.yn d.yn))
    · change π Y * π (X 9) = 0
      rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr d.curvature
    change π Y * π (X 19) = 0
    rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr d.phase
  have he : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (d.JE d.section_mem)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (Test.first_zero sys hc
    (d.ready.matches π he (j := sign v k) hc.sq) (d.number E) ht hf i hi)

/-- Lift the projected quadratics. Here linear terms containing c, W,
inverse curvature or the first cosine have to cancel exactly. -/
theorem second :
    value (Ideal.Quotient.mk J ∘ slots X (sign v k) Y) Test.targetP = 0 ∧
    value (Ideal.Quotient.mk J ∘ slots X (sign v k) Y) Test.targetQ = 0 := by
  let π := Ideal.Quotient.mk J
  have hc := d.cut le_rfl le_rfl d.mixed (d.first sys ht)
  have he : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr d.section_mem
  exact Test.quad_zero sys hc
    (d.ready.matches π he (j := sign v k) hc.sq) (d.number J) ht

theorem linear {L : Ideal R} (hl : E ≤ L) (hy : Y ∈ L) :
    let π := Ideal.Quotient.mk L
    π (g v) = 0 ∧ π (X 40+5) = 0 ∧ π (X 41+45*v) = 0 ∧ π (X 42-2550*v) = 0 := by
  let π := Ideal.Quotient.mk L
  let j := sign v k
  let s := π ∘ slots X j Y
  have hc : Cut s := d.cut (d.JE.trans hl) le_rfl (d.mixed.trans (d.JE.trans hl)) (d.first sys ht)
  have he : π t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hl (d.JE d.section_mem))
  have hm : Matches π X s := d.ready.matches π he hc.sq
  have hz (i : ℕ) (hi : i < 4) : s (i+1) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hl (d.first sys ht i hi))
  have hy' : s 7 = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have h1 : s 1 = 0 := hz 0 (by decide)
  have h2 : s 2 = 0 := hz 1 (by decide)
  have h3 : s 3 = 0 := hz 2 (by decide)
  have h4 : s 4 = 0 := hz 3 (by decide)
  have hv := hm 12 (by unfold primary; decide)
  have ha := hm 40 (by unfold primary; decide)
  have hb := hm 41 (by unfold primary; decide)
  have hs := hm 42 (by unfold primary; decide)
  simp only [initialForm,shift,value,h1,h2,h3,h4,hy',Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,mul_zero,add_zero,d.v_eq,map_mul,map_ofNat] at hv ha hb hs
  have hu : IsUnit (25 : R ⧸ L) := d.number L 25 (by decide)
  have hv' : π v = -s 0 := by
    apply hu.mul_left_cancel
    linear_combination -hv
  change π (g v) = 0 ∧ π (X 40+5) = 0 ∧ π (X 41+45*v) = 0 ∧ π (X 42-2550*v) = 0
  simp only [g,map_add,map_sub,map_mul,map_pow,map_one,map_ofNat,hv',← ha,← hb,← hs]
  refine ⟨?_,by ring,by ring,by ring⟩
  linear_combination hc.sq

end Orders
end
end QS.IndependentClock.Horizon.Fiber
