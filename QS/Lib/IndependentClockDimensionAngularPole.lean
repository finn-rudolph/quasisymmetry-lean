module

public import QS.Lib.IndependentClockDimensionFrameControl
public import QS.Lib.IndependentClockDimensionScaleChoice
import Mathlib.Tactic.Linarith

/-! Exclude moving angular directions at the generic pole. Use
the largest of the five normal coordinates for the second scale. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.Polar MomentField Direction Pole.Double

variable {K : Type*} [Field K] [Algebra ℝ K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K}

def Based (B : IntermediateField ℝ K) (x : ℕ → K) :=
  ∀ u, Ground x u → u ∈ B

structure Angular (B : IntermediateField ℝ K) (o : K → ℚ) (x : ℕ → K) : Prop where
  scale : Scale x o 5
  regular : OrdGe o (x 5^2*x 43) 0
  a : Higher o ((x 5)⁻¹*x 40) 0
  l : Higher o (((x 5)⁻¹)^2*x 42+2*((x 5)⁻¹*x 41)) 0
  c : Higher o (angle ((x 5)⁻¹*x 12) ((x 5)⁻¹*x 41)) 0
  tilt : Higher o ((x 5)⁻¹*x 4) 0
  varies : ¬Over B o ((x 5)⁻¹*x 41)

omit [Algebra ℝ K] in
private theorem select {a l c z e : K} (ho : IsOrder o) (ha : Higher o a 0)
    (hl : Higher o l 0) (hc : Higher o c 0) (hz : Higher o z 0) (he : Higher o e 0)
    (hn : e ≠ 0) : ∃ r A L C X E, Higher o r 0 ∧ Pivot A L C X E ∧
      a = r*A ∧ l = r*L ∧ c = r*C ∧ z = r*X ∧ e = r*E ∧
      OrdGe o A 0 ∧ OrdGe o L 0 ∧ OrdGe o C 0 ∧ OrdGe o X 0 ∧ OrdGe o E 0 := by
  obtain ⟨r,hr,hr',hb⟩ := choose o [a,l,c,z,e] (by simp) hn
  have div (u) (hu : u ∈ [a,l,c,z,e]) : OrdGe o (u/r) 0 := by
    simpa only [sub_self] using ho.ge_div (hb u hu) hr'
  have fact (u : K) : u = r*(u/r) := (mul_div_cancel₀ _ hr').symm
  refine ⟨r,a/r,l/r,c/r,z/r,e/r,?_,?_,fact _,fact _,fact _,fact _,fact _,
    div _ (by simp),div _ (by simp),div _ (by simp),div _ (by simp),div _ (by simp)⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl <;> assumption
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp [Pivot,div_self hr']

theorem Angular.exclude [CharZero K] (w : Angular B o x) (ho : IsOrder o)
    (hu : ∀ y ∈ B, y ≠ 0 → o y = 0) (hf : Based B x) (z : Orbit x D) : False := by
  let e := (x 5)⁻¹
  let t := e*x 12
  let b := e*x 41
  have hn := w.scale.nz
  have he : Higher o e 0 := .inr (by unfold e; rw [ho.inv hn]; exact neg_pos.mpr w.scale.neg)
  obtain ⟨r,A,L,C,X,E,hr,hp,ha,hl,hc,hx,hE,h₁,h₂,h₃,h₄,h₅⟩ :=
    select ho w.a w.l w.c w.tilt he (inv_ne_zero hn)
  have p : Frame x D e t b r A L C X E :=
    ⟨z,inv_mul_cancel₀ hn,rfl,rfl,ha,hl,hc,hx,hE,hp⟩
  have hb (i) (hi : i ∈ weights) : OrdGe o (e*x i) 0 := by
    have h := ho.ge_mul (OrdGe.of_eq (ho.inv hn)) (w.scale.bound i hi)
    simpa only [neg_add_cancel] using h
  have bg {u} (hv : u ∈ B) : OrdGe o u 0 :=
    or_iff_not_imp_left.mpr fun hu' => (hu _ hv hu').ge
  have hg : ∀ y ∈ Generators x t b r A L C X E, OrdGe o y 0 := by
    rintro _ (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|hy)
    · exact hb 12 (by decide)
    · exact hb 41 (by decide)
    · exact hr.ge
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact w.regular
    · exact bg (inv_mem (ofNat_mem B 2))
    exact bg (hf _ hy)
  have hN : x 1^2*x 2 ≠ 0 := by
    have hk : x 0*x 1 ≠ 0 := z.model.guard_k.symm ▸ one_ne_zero
    have hn' : x 2*x 3 ≠ 0 := z.model.guard_nu.symm ▸ one_ne_zero
    exact mul_ne_zero (pow_ne_zero _ (right_ne_zero_of_mul hk)) (left_ne_zero_of_mul hn')
  have hN' : x 1^2*x 2 ∈ B :=
    B.mul_mem (pow_mem (hf _ ⟨1,by decide,by decide,by decide,by decide,by decide,rfl⟩) 2)
      (hf _ ⟨2,by decide,by decide,by decide,by decide,by decide,rfl⟩)
  exact p.exclude ho ⟨le_top,hu⟩ hg hr
    (not_or.mpr ⟨hN,by rw [hu _ hN' hN];exact lt_irrefl _⟩) w.varies

end QS.IndependentClock.Slice
