module

public import QS.Proofs.AlgFastConicPrime
public import QS.Proofs.AlgFastBranchFaces
public import QS.Lib.IndependentClockExclusionSpecial
public import QS.Lib.IndependentClockDimensionProjective
import Mathlib.Tactic.Ring

/-! Read rational expressions in a centred valuation. Represent
an element by a fraction with denominator outside the prime. This
allows a change of projective pivot even when the new pivot is not
a unit of the original affine algebra. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ParticularAlg

variable {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
  {F : Type} [Field F] {φ : A.toSubring →+* F}

structure Centre (V : ValuationSubring Germ) {A : Subalgebra ℂ Germ} {F : Type}
    [Field F] [Algebra ℂ F] (φ : A.toSubring →+* F) : Prop where
  bounded : A.toSubring ≤ V.toSubring
  constants : ∀ c : ℂ, φ ⟨algebraMap ℂ Germ c,A.algebraMap_mem c⟩ = algebraMap ℂ F c
  zero : ∀ a : A.toSubring, V.valuation a.val < 1 ↔ φ a = 0

def Seen {A : Subalgebra ℂ Germ} {F : Type} [Field F] (φ : A.toSubring →+* F)
    (u : Germ) (a : F) : Prop :=
  ∃ x d : A.toSubring, φ d ≠ 0 ∧ x.val = u*d.val ∧ φ x = a*φ d

namespace Seen

variable {u v : Germ} {a b : F}

theorem exact_val (x : A.toSubring) : Seen φ x.val (φ x) :=
  ⟨x,1,by simp,by simp,by simp⟩

theorem scalar [Algebra ℂ F] (c : Centre V φ) (k : ℂ) : Seen φ (algebraMap ℂ Germ k) (algebraMap ℂ F k) :=
  ⟨⟨_,A.algebraMap_mem k⟩,1,by simp,by simp,by rw [c.constants,map_one,mul_one]⟩

theorem num (φ : A.toSubring →+* F) (n : ℕ) : Seen φ n n := by
  simpa only [map_natCast,Subring.coe_natCast] using exact_val (φ := φ) (n : A.toSubring)

theorem one (φ : A.toSubring →+* F) : Seen φ 1 1 := by simpa using num φ 1
theorem two (φ : A.toSubring →+* F) : Seen φ 2 2 := by simpa using num φ 2
theorem four (φ : A.toSubring →+* F) : Seen φ 4 4 := by simpa using num φ 4

theorem add (h : Seen φ u a) (k : Seen φ v b) : Seen φ (u+v) (a+b) := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  obtain ⟨y,e,he,hy,hg⟩ := k
  refine ⟨x*e+y*d,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · simp only [Subring.coe_add,Subring.coe_mul,hx,hy]; ring
  simp only [map_add,map_mul,hf,hg]; ring

theorem neg (h : Seen φ u a) : Seen φ (-u) (-a) := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  exact ⟨-x,d,hd,by rw [Subring.coe_neg,hx]; exact (neg_mul u d.val).symm,by rw [map_neg,hf,neg_mul]⟩

theorem sub (h : Seen φ u a) (k : Seen φ v b) : Seen φ (u-v) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Seen φ u a) (k : Seen φ v b) : Seen φ (u*v) (a*b) := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  obtain ⟨y,e,he,hy,hg⟩ := k
  refine ⟨x*y,d*e,by rw [map_mul]; exact mul_ne_zero hd he,?_,?_⟩
  · simp only [Subring.coe_mul,hx,hy]; ring
  simp only [map_mul,hf,hg]; ring

theorem pow (h : Seen φ u a) (n : ℕ) : Seen φ (u^n) (a^n) := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  exact ⟨x^n,d^n,by rw [map_pow]; exact pow_ne_zero _ hd,by simp [hx,mul_pow],
    by simp [hf,mul_pow]⟩

theorem nz (h : Seen φ u a) (ha : a ≠ 0) : u ≠ 0 := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  intro hu
  have he : x = 0 := Subtype.ext (by rw [hx,hu,zero_mul];rfl)
  exact mul_ne_zero ha hd (hf.symm.trans (by rw [he,map_zero]))

theorem inv (h : Seen φ u a) (ha : a ≠ 0) : Seen φ u⁻¹ a⁻¹ := by
  have hu := h.nz ha
  obtain ⟨x,d,hd,hx,hf⟩ := h
  exact ⟨d,x,by rw [hf];exact mul_ne_zero ha hd,
    by rw [hx,inv_mul_cancel_left₀ hu],by rw [hf,inv_mul_cancel_left₀ ha]⟩

theorem div (h : Seen φ u a) (k : Seen φ v b) (hb : b ≠ 0) : Seen φ (u/v) (a/b) := by
  simpa only [div_eq_mul_inv] using h.mul (k.inv hb)

variable [Algebra ℂ F]

theorem unit (c : Centre V φ) (d : A.toSubring) (hd : φ d ≠ 0) :
    V.valuation d.val = 1 :=
  le_antisymm ((V.valuation_le_one_iff _).mpr (c.bounded d.property))
    (le_of_not_gt (mt (c.zero d).mp hd))

theorem mem (h : Seen φ u a) (c : Centre V φ) : u ∈ V := by
  obtain ⟨x,d,hd,hx,_⟩ := h
  have hh := (V.valuation_le_one_iff _).mpr (c.bounded x.property)
  rw [hx,map_mul,unit c _ hd,mul_one] at hh
  exact (V.valuation_le_one_iff _).mp hh

theorem small (h : Seen φ u a) (c : Centre V φ) : V.valuation u < 1 ↔ a = 0 := by
  obtain ⟨x,d,hd,hx,hf⟩ := h
  have hh := c.zero x
  rw [hx,map_mul,unit c _ hd,mul_one,hf,mul_eq_zero,or_iff_left hd] at hh
  exact hh

end Seen
end

/-! Use the entire residue field of a rational order, with its
induced embedding of complex constants. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock MomentField IsLocalRing

theorem residue_field {K : Type} [Field K] {o : K → ℚ} (ho : IsOrder o)
    (i : ℂ →+* K) (hi : ∀ c, OrdGe o (i c) 0) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (π : ho.valuationSubring.toSubring →+* F),
      (∀ a, π a = 0 ↔ Higher o a.val 0) ∧
      ∀ c, π ⟨i c,ho.mem_valuationSubring.mpr (hi c)⟩ = algebraMap ℂ F c := by
  let V := ho.valuationSubring
  let j : ℂ →+* V := i.codRestrict V.toSubring (fun c => ho.mem_valuationSubring.mpr (hi c))
  let f := residue V
  exact ⟨ResidueField V,inferInstance,(f.comp j).toAlgebra,f,
    fun a => ClockExclusion.Special.small (v := ho) a,fun _ => rfl⟩

theorem at_centre {k g : Germ} (v : Place k g)
    {A : Subalgebra ℂ Germ} (ha : A.toSubring ≤ v.V.toSubring) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra ℂ F) (π : A.toSubring →+* F), Centre v.V π := by
  obtain ⟨F,_,_,f,hf,hc⟩ := residue_field v.order (algebraMap ℂ Germ)
    (fun c => v.bounded ((base k).algebraMap_mem c))
  let j : A.toSubring →+* v.order.valuationSubring.toSubring := Subring.inclusion
    (fun _ hx => v.order.mem_valuationSubring.mpr (ha hx))
  exact ⟨F,inferInstance,inferInstance,f.comp j,ha,hc,fun a =>
    v.small_iff.symm.trans (hf (j a)).symm⟩

end

/-! The image of a weighted affine chart, with a change of scale
to any nonzero linear coordinate. The ambient Laurent field is fixed
throughout this change. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock Pressure IndependentClock

variable {R : Subalgebra ℂ Germ} {F : Type} [Field F]
  {φ : R.toSubring →+* F} {e : Germ} {y : ℕ → F} {w : Polar}

structure View (φ : R.toSubring →+* F) (w : Polar) (e : Germ) (y : ℕ → F) : Prop where
  zero : Seen φ e 0
  x : Seen φ (e*w.X) (y 4)
  p : Seen φ (e*w.p) (y 5)
  t : Seen φ (e*w.T) (y 12)
  a : Seen φ (e*w.α) (y 40)
  b : Seen φ (e*w.β) (y 41)
  s : Seen φ (e^2*LaurentSeries.derivative ℂ w.β) (y 42)

namespace View

theorem of_lift {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
    {e : R.toSubring} {x : ℕ → R.toSubring}
    (l : Shell.Lift e (state h) x quad) (hz : φ e = 0) :
    View φ (polar h) e.val (φ ∘ x) := by
  have hh (i : ℕ) (hi : i ∈ quad) : Seen φ (Shell.point e.val (state h) i) (φ (x i)) := by
    rw [← l i hi]; exact Seen.exact_val _
  have hu (i : ℕ) (hi : i ∈ quad) (ho : Shell.order i = 1) :
      Seen φ (e.val * state h i) (φ (x i)) := by
    simpa only [Shell.point,ho,pow_one] using hh i hi
  exact ⟨hz ▸ Seen.exact_val (φ := φ) e,hu 4 (by decide) (by decide),
    hu 5 (by decide) (by decide),hu 12 (by decide) (by decide),
    hu 40 (by decide) (by decide),hu 41 (by decide) (by decide),hh 42 (by decide)⟩

variable (q : View φ w e y) {z : Germ} {j : ℕ}
include q

theorem pivot (hz : Seen φ (e*z) (y j)) (hn : y j ≠ 0) :
    z ≠ 0 ∧ View φ w z⁻¹ (Slice.chart y j) := by
  have h := hz.inv hn
  obtain ⟨he,hz'⟩ := mul_ne_zero_iff.mp (hz.nz hn)
  have heq : (e*z)⁻¹*e = z⁻¹ := by rw [mul_inv_rev,mul_assoc,inv_mul_cancel₀ he,mul_one]
  have hu {a : Germ} {i : ℕ} (hi : i ≠ 42) (ha : Seen φ (e*a) (y i)) :
      Seen φ (z⁻¹*a) (Slice.chart y j i) := by
    simpa only [Slice.chart,hi,↓reduceIte,pow_one,← mul_assoc,heq] using h.mul ha
  refine ⟨hz',?_,hu (by decide) q.x,hu (by decide) q.p,hu (by decide) q.t,
    hu (by decide) q.a,hu (by decide) q.b,?_⟩
  · simpa only [heq,mul_zero] using h.mul q.zero
  change Seen φ _ ((y j)⁻¹^2*y 42)
  rw [← heq,mul_pow,mul_assoc]
  exact (h.pow 2).mul q.s

theorem finite_p (hp : y 5 ≠ 0) : w.p ≠ 0 ∧ View φ w w.c (Slice.chart y 5) :=
  q.pivot q.p hp

end View
end

end QS.Conic20
