module

public import QS.Lib.ClockCurveExclusionFull
public import QS.Lib.ClockCurveExclusionSpectrum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! The global product calculation shared by K and O. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def scaledF := c u.n^2 * u.F
def scaledV := c u.n^2 * u.V
def S (L : ℂ) := u.g * (L-1)
def phaseAt (r : ℂ) := c r * u.z

/-- A single place, before comparing with the others. -/
structure FullAt {u : Curve} (v : EndPlace u) (r L : ℂ) : Prop extends Coeff u r L where
  f_top : u.scaledF - c (2*u.g*r)*u.z ∈ v.reg
  v_top : TopTwo v.toPlace u.z u.scaledV (2*u.g*r^2) (4*u.S L*r)

def Full := ∀ v : EndPlace u, ∃ r L : ℂ, FullAt v r L

def Common (r L : ℂ) := ∀ v : EndPlace u, FullAt v r L

def Clean := Ordinary u.z u.K ∧ Ordinary u.z u.F

structure Chart (u : Curve) (r L : ℂ) : Prop extends Coeff u r L where
  real_S : conj (u.S L) = u.S L
  guard : r * conj r ≠ 1
  scale : u.n^4 = 4 * (u.S L ^ 2 - u.g * conj u.g) * (r * conj r - 1)^2
  f_val : u.scaledF = c (2*u.S L*(r*conj r+1)) +
    2*c u.g*u.phaseAt r + 2*c (conj u.g)*laurentConj (u.phaseAt r)
  v_val : u.scaledV = 2*c u.g*u.phaseAt r^2 + 4*c (u.S L)*u.phaseAt r + 2*c (conj u.g)

variable {u} {r L : ℂ}

theorem Clean.scaledF_ord (h : u.Clean) : Ordinary u.z u.scaledF :=
  fun v hv => v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (h.2 v hv)

/-- At an ordinary place K and F regular imply A regular by the product,
including at zeros of K and in the presence of ramification. -/
theorem Clean.A_ord (h : u.Clean) : Ordinary u.z u.A := by
  intro v hv
  have hk := h.1 v hv
  have hf := h.2 v hv
  have hm : u.A^2 ∈ v.reg := by
    rw [show u.A^2 = 2*u.K*u.F - u.K^2 - 1 by rw [u.F_id]; ring]
    exact v.reg.sub_mem (v.reg.sub_mem (v.reg.mul_mem
      (v.reg.mul_mem (ofNat_mem _ _) hk) hf) (v.reg.pow_mem hk _)) v.reg.one_mem
  by_cases hn : u.A = 0
  · exact Or.inl hn
  have ho := (v.mem.mp hm).resolve_left (pow_ne_zero 2 hn)
  rw [v.law.pow hn] at ho
  exact Or.inr (nonneg_of_mul_nonneg_right ho (by norm_num))

theorem Clean.scaledV_ord (h : u.Clean) : Ordinary u.z u.scaledV := by
  intro v hv
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (v.reg.add_mem
    (v.reg.sub_mem (h.1 v hv) (h.2 v hv)) (v.reg.mul_mem (v.const _) (h.A_ord v hv)))

theorem scaled_product (u : Curve) :
    u.scaledV * laurentConj u.scaledV = u.scaledF^2 - c u.n^4 := by
  rw [scaledV, scaledF, map_mul, map_pow, u.cn', mul_mul_mul_comm, u.product]
  ring

theorem Common.coeff (h : u.Common r L) : Coeff u r L :=
  (h (Classical.choice u.infinity)).toCoeff

theorem Common.spectrum (h : u.Common r L) (ho : u.Clean) :
    (∃ a : ℂ, u.scaledF = c a +
      2*c u.g*u.phaseAt r + 2*c (conj u.g)*laurentConj (u.phaseAt r)) ∧
    u.scaledV = 2*c u.g*u.phaseAt r^2 + 4*c (u.S L)*u.phaseAt r + 2*c (conj u.g) := by
  have hf (v : Place) (hv : v.o u.z < 0) : u.scaledF - c (2*u.g*r)*u.z ∈ v.reg :=
    (h ⟨v,hv⟩).f_top
  have hr : laurentConj u.scaledF = u.scaledF := by
    rw [scaledF, map_mul, map_pow, u.cn', u.cF]
  obtain ⟨a, ha, _⟩ := u.phase.sine hr ho.scaledF_ord hf
  have hg := h.coeff.ng
  have hn := h.coeff.nr
  have hv := u.phase.descend (d := 2*u.g*r^2) (b := 4*u.S L*r)
    (mul_ne_zero (mul_ne_zero two_ne_zero hg) (pow_ne_zero _ hn))
    ho.scaledV_ord (N := u.n^4) (by rw [map_pow]; exact u.scaled_product) hf (fun v hv => (h ⟨v,hv⟩).v_top)
  constructor
  · refine ⟨a, ?_⟩
    rw [ha, phaseAt, map_mul laurentConj, conj_c, u.phase.star]
    simp only [map_mul, map_ofNat]
    ring
  · rw [hv, show (2*u.g*r)^2 / (2*u.g*r^2) = 2*u.g by field_simp, phaseAt]
    simp only [map_mul, map_pow, map_ofNat]
    ring

theorem Common.chart (h : u.Common r L) (ho : u.Clean) : Chart u r L := by
  obtain ⟨⟨a, hf⟩, hv⟩ := h.spectrum ho
  have hw : laurentConj u.scaledV =
      2*c (conj u.g)*laurentConj (u.phaseAt r)^2 +
      4*c (conj (u.S L))*laurentConj (u.phaseAt r) + 2*c u.g := by
    rw [hv]
    simp only [map_add, map_mul, map_pow, map_ofNat, conj_c, starRingEnd_self_apply]
  obtain ⟨hs, ha, hn, he⟩ := product_middle (S := u.S L) (a := a) u.phase h.coeff.nr
    h.coeff.ng u.nn u.n_conj (by
      have hp := u.scaled_product
      rw [hw, hv, hf] at hp
      exact hp)
  exact ⟨h.coeff, hs, hn, he, by rwa [ha] at hf, hv⟩

end

end QS.ClockCurve.Curve
