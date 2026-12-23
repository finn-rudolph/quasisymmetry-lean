module

public import QS.Lib.ClockCurveExclusionChart
public import QS.Lib.ClockCurveExclusionProfiles
public import QS.Lib.ClockCurveExclusionSinusoid
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Separate local restrictions on the three remaining kinds of logarithmic pole from the
comparison of the profiles. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open LaurentSeries TaylorField ActiveClock
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def NoEarly := ¬ u.present 1 1 ∧ ¬ u.present 2 2 ∧ ¬ u.present 3 3

def Half :=
  u.Signature 0 (1/12) ∧ u.NoEarly ∧ u.present 4 2 ∧ ¬ u.present 4 4

def Matched :=
  u.Signature (-1/2) (1/6) ∧ ¬ u.present 1 1 ∧ ¬ u.present 3 3 ∧ ¬ u.present 4 4

def Slow :=
  u.Signature (3/2) (7/2) ∧ u.NoEarly ∧ ¬ u.present 3 1

/-- The needed consequences of the bounded-spin expansion. The number b
is 1−R. Only the leading comparison of p and x is needed at one place. -/
structure BoundedAt {u : Curve} (v : EndPlace u) (b : ℂ) : Prop where
  tilt : v.small (u.x - c (-Complex.I * u.n))
  ratio : v.small (u.p - c b * u.x)
  regular : u.F ∈ v.reg ∧ u.G ∈ v.reg

def LocalType {u : Curve} (v : EndPlace u) :=
  (u.Half ∧ BoundedAt v (1/2)) ∨ (u.Matched ∧ BoundedAt v 0) ∨
  u.Slow ∨ ∃ r L, FullAt v r L

def IrregularAt (v : Place) :=
  u.present 1 1 ∧ u.B = 0 ∧
    ((0 < v.o u.k ∧ u.d₀ = 33/16 ∧ u.d.profiles.I₂ = 0) ∨
     (v.o u.k = 0 ∧ u.d₀ = 3 ∧ u.C₂₁ = 0))

def FiniteBounds := ∀ v : Place, v.o u.z = 0 → 0 ≤ v.o u.k →
  u.G ∈ v.reg ∧ (u.F ∈ v.reg ∨ u.IrregularAt v)

def NoPole := ∀ v : Place, v.o u.z = 0 → 0 ≤ v.o u.k

theorem NoPole.K_ord {u : Curve} (h : u.NoPole) : Ordinary u.z u.K :=
  fun v hv => v.reg.pow_mem (Or.inr (h v hv)) 2

theorem NoPole.clean {u : Curve} (h : u.NoPole) (hf : u.FiniteBounds)
    (he : ∀ v : Place, v.o u.z = 0 → u.IrregularAt v → u.F ∈ v.reg) : u.Clean := by
  refine ⟨h.K_ord, ?_⟩
  exact fun v hv => (hf v hv (h v hv)).2.elim id (he v hv)

theorem classification (h : ∀ v : EndPlace u, LocalType v) :
    (u.Half ∧ ∀ v : EndPlace u, BoundedAt v (1/2)) ∨
    (u.Matched ∧ ∀ v : EndPlace u, BoundedAt v 0) ∨ u.Slow ∨ u.Full := by
  by_cases ha : u.Half
  · refine Or.inl ⟨ha, fun v => ?_⟩
    rcases h v with ⟨_,he⟩ | ⟨hm,_⟩ | hs | ⟨_,_,hf⟩
    · exact he
    · have hq := ha.1.2.2.1.symm.trans hm.1.2.2.1
      norm_num at hq
    · have hq := ha.1.2.2.1.symm.trans hs.1.2.2.1
      norm_num at hq
    · exact False.elim ((show u.SmallType from Or.inl ha.1).no_full hf.toCoeff)
  by_cases hm : u.Matched
  · refine Or.inr (Or.inl ⟨hm, fun v => ?_⟩)
    rcases h v with ⟨ha',_⟩ | ⟨_,he⟩ | hs | ⟨_,_,hf⟩
    · exact (ha ha').elim
    · exact he
    · have hq := hm.1.2.2.1.symm.trans hs.1.2.2.1
      norm_num at hq
    · exact False.elim ((show u.SmallType from Or.inr (Or.inr hm.1)).no_full hf.toCoeff)
  by_cases hs : u.Slow
  · exact Or.inr (Or.inr (Or.inl hs))
  exact Or.inr (Or.inr (Or.inr fun v =>
    ((h v).resolve_left (fun h' => ha h'.1) |>.resolve_left
      (fun h' => hm h'.1)).resolve_left hs))

theorem bounded_conic {b : ℂ} (hb : ∀ v : EndPlace u, BoundedAt v b)
    (h : u.NoPole) (hf : u.FiniteBounds) (ha : ¬ u.present 1 1) :
    u.Conic b := by
  have ho := h.clean hf fun _ _ ex => (ha ex.1).elim
  have hg : Ordinary u.z u.G := fun v hv => (hf v hv (h v hv)).1
  obtain ⟨a, he, _⟩ := u.phase.constant u.cF ho.2 (fun v hv => (hb ⟨v,hv⟩).regular.1)
  obtain ⟨t, ht, _⟩ := u.phase.constant u.cG hg (fun v hv => (hb ⟨v,hv⟩).regular.2)
  let v := Classical.choice u.infinity
  obtain ⟨hx, hv⟩ := (hb v).tilt.unit (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn)
  exact u.conic (by rw [he, derivative_C]) (by rw [ht, derivative_C]) hx hv (hb v).ratio

theorem Full.common {u : Curve} (h : u.Full) (ha : u.present 1 1 ∨ u.present 2 2)
    (hex : u.g = -1 → ¬ u.present 2 2 →
      ∀ (v w : EndPlace u) (r L r' L' : ℂ), FullAt v r L → FullAt w r' L' → L = L') :
    ∃ r L, u.Common r L := by
  let v := Classical.choice u.infinity
  obtain ⟨r, L, hv⟩ := h v
  refine ⟨r, L, ?_⟩
  intro w
  obtain ⟨r', L', hw⟩ := h w
  have he := hv.toCoeff.L_common hw.toCoeff (fun hg hn => hex hg hn v w r L r' L' hv hw)
  have hr : r = r' := ha.elim
    (fun h₁ => hv.toCoeff.first_common hw.toCoeff h₁ he)
    (fun h₂ => hv.toCoeff.second_common hw.toCoeff h₂)
  rwa [he,hr]

end

end QS.ClockCurve.Curve
