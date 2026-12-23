module

public import QS.Lib.IndependentClockDimensionCurves
public import QS.Lib.IndependentClockDimensionAngularPole
import Mathlib.Tactic.Ring

/-! Return from the homogeneous system to the three normalized
charts. In the isotropic case we eliminate the sign j to obtain
four polynomial equations on normal coordinates. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock ActiveClock.Polar MomentField Direction

variable {K F : Type*} [Field K] [Algebra ℝ K] [Field F] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K}

def ratio (x : ℕ → K) (j i : ℕ) := (x j)⁻¹*x i

def second (x : ℕ → K) (j : ℕ) := ((x j)⁻¹)^2*x 42

structure Vertical (B : IntermediateField ℝ K) (o : K → ℚ) (x : ℕ → K) : Prop where
  scale : Scale x o 40
  tilt : Higher o (ratio x 40 4) 0
  p : Higher o (ratio x 40 5) 0
  y : Higher o (ratio x 40 12) 0
  jet : Higher o (second x 40 ^ 2+4) 0
  varies : ¬Over B o (ratio x 40 41)

structure Isotropic (B : IntermediateField ℝ K) (o : K → ℚ) (x : ℕ → K) : Prop where
  scale : Scale x o 4
  varies : ¬Over B o (ratio x 4 5)
  a : Higher o ((1+4*ratio x 4 5)*ratio x 4 40+ratio x 4 5) 0
  b : Higher o (ratio x 4 5*ratio x 4 41+ratio x 4 12*(ratio x 4 40+2*ratio x 4 5)) 0
  s : Higher o (ratio x 4 5*(2*second x 4)+ratio x 4 12*(ratio x 4 5+ratio x 4 40+
    4*ratio x 4 5*ratio x 4 40-4*ratio x 4 40^2-8*ratio x 4 5^2)) 0
  g : Higher o (ratio x 4 5^2+ratio x 4 12^2) 0

namespace Face

variable {ho : IsOrder o} {π : (flat ho).ring →+* F} [Algebra B F] (c : Residue (ho := ho) B π)
  {y : ℕ → F}

include c

theorem vertical (f : Face (ho := ho) π x 40 y) (h : Shell.V B y) : Vertical B o x := by
  obtain ⟨hx,hp,hv,hs,ht⟩ := h
  exact ⟨f.scale,(f.first 4 (by decide)).small c hx,(f.first 5 (by decide)).small c hp,
    (f.first 12 (by decide)).small c hv,((f.last.pow 2).add (Rep.num (ho := ho) π 4)).small c hs,
    fun h => ht (((f.first 41 (by decide)).algebraic c).mp h)⟩

theorem angular [CharZero F] (f : Face (ho := ho) π x 5 y) (z : Orbit x D)
    (h : Shell.A B y) : Angular B o x := by
  obtain ⟨hx,ha,hl,hc,hg,ht⟩ := h
  have hb := f.first 41 (by decide)
  have hv := f.first 12 (by decide)
  have h₂ := Rep.num (ho := ho) π 2
  have hn := (Rep.one (ho := ho) π).add (hv.pow 2)
  refine ⟨f.scale,?_,(f.first 40 (by decide)).small c ha,(f.last.add (h₂.mul hb)).small c hl,
    (((hb.add (h₂.mul hv)).pow 2).sub (h₂.mul hn)).small c (sub_eq_zero.mpr hc),
    (f.first 4 (by decide)).small c hx,fun h => ht ((hb.algebraic c).mp h)⟩
  have hu := ((Rep.num (ho := ho) π 24).mul hn).inv c (mul_ne_zero (by norm_num) hg)
  have he : x 5^2*x 43 = (24*(1+((x 5)⁻¹*x 12)^2))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hh := f.scale.nz
    calc
      _ = 24*x 43*((x 5)^2+(x 5*(x 5)⁻¹)^2*x 12^2) := by ring
      _ = 1 := by rw [mul_inv_cancel₀ hh,one_pow,one_mul]; exact z.guard
  rw [he]
  exact hu.ge

theorem isotropic (f : Face (ho := ho) π x 4 y) (h : Shell.I B y) : Isotropic B o x := by
  obtain ⟨ht,j,hj,hv,hb,ha,hs⟩ := h
  have hp := f.first 5 (by decide)
  have hw := f.first 12 (by decide)
  have hr := f.first 40 (by decide)
  have h₂ := Rep.num (ho := ho) π 2
  have h₄ := Rep.num (ho := ho) π 4
  have h₈ := Rep.num (ho := ho) π 8
  have hq := (((hp.add hr).add ((h₄.mul hp).mul hr)).sub (h₄.mul (hr.pow 2))).sub (h₈.mul (hp.pow 2))
  refine ⟨f.scale,fun h => ht ((hp.algebraic c).mp h),
    ((((Rep.one (ho := ho) π).add (h₄.mul hp)).mul hr).add hp).small c ha,
    ((hp.mul (f.first 41 (by decide))).add (hw.mul (hr.add (h₂.mul hp)))).small c ?_,
    ((hp.mul (h₂.mul f.last)).add (hw.mul hq)).small c ?_,
    ((hp.pow 2).add (hw.pow 2)).small c ?_⟩
  · rw [sub_eq_zero.mp hb,eq_neg_of_add_eq_zero_left hv]
    ring
  · rw [sub_eq_zero.mp hs,eq_neg_of_add_eq_zero_left hv]
    ring
  rw [eq_neg_of_add_eq_zero_left hv,neg_sq,mul_pow,eq_neg_of_add_eq_zero_left hj]
  ring

end Face

theorem families [CharZero K] {j} (s : Shell.Site B o D x j) :
    Vertical B o x ∨ Angular B o x ∨ Isotropic B o x := by
  obtain ⟨F,_,_,_,π,S,_,δ,y,m,f,c,w,h⟩ := s.project
  rcases Shell.quartic_curves B h f ⟨j,s.scale.index,w.one⟩ (w.moves c s.pole) with
    ⟨ha,hv⟩|⟨hp,hu⟩|⟨hx,hi⟩
  · exact Or.inl ((w.change c (by decide) ha).vertical c hv)
  · exact Or.inr (Or.inl ((w.change c (by decide) hp).angular c s.orbit hu))
  exact Or.inr (Or.inr ((w.change c (by decide) hx).isotropic c hi))

end QS.IndependentClock.Slice
