module

public import QS.Lib.ClockCurveExclusionPrincipal
import Mathlib.Tactic.NormNum

/-! Transfer to separate Laurent polynomials for K and G. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField
open scoped ComplexConjugate

noncomputable section

variable (u : Curve)

def LaurentKG (r L : ℂ) :=
  (∃ k₀ : ℂ, conj k₀ = k₀ ∧
    u.scaledK = c k₀ + u.topK r L + laurentConj (u.topK r L)) ∧
  (∃ g₀ : ℂ, conj g₀ = g₀ ∧
    u.scaledG = c g₀ + u.topG r L + laurentConj (u.topG r L))

theorem scaledK_star : laurentConj u.scaledK = u.scaledK := by
  rw [scaledK, mul_pow, ← show u.K = u.k^2 from rfl, map_mul, map_pow, u.cn', u.cK]

theorem scaledG_star : laurentConj u.scaledG = u.scaledG := by
  rw [scaledG, map_mul, map_pow, u.cn', u.cG]

variable {u} {r L : ℂ}

theorem NoPole.G_ord (h : u.NoPole) (hf : u.FiniteBounds) : Ordinary u.z u.G :=
  fun v hv => (hf v hv (h v hv)).1

theorem NoPole.sum_ord (h : u.NoPole) (hf : u.FiniteBounds) :
    Ordinary u.z (u.H (-1) 0) := by
  intro v hv
  rw [H, Complex.ofReal_zero, map_zero, zero_mul, sub_zero]
  exact v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (v.reg.sub_mem (h.G_ord hf v hv)
    (v.reg.mul_mem (v.const _) (h.K_ord v hv)))

theorem NoPole.laurentKG (h : u.NoPole) (hf : u.FiniteBounds)
    (hi : ∀ v : EndPlace u, IntegralTop v r L) : u.LaurentKG r L := by
  have hK : Ordinary u.z u.scaledK := fun v hv =>
    v.reg.pow_mem (v.reg.mul_mem (v.const _) (Or.inr (h v hv))) _
  have hG : Ordinary u.z u.scaledG := fun v hv =>
    v.reg.mul_mem (v.reg.pow_mem (v.const _) _) (h.G_ord hf v hv)
  have hp (v : Place) (hv : 0 ≤ v.o u.z) : u.topK r L ∈ v.reg :=
    v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem (Or.inr hv) _))
      (v.reg.mul_mem (v.const _) (Or.inr hv))
  have hq (v : Place) (hv : 0 ≤ v.o u.z) : u.topG r L ∈ v.reg :=
    v.reg.add_mem (v.reg.mul_mem (v.const _) (v.reg.pow_mem (Or.inr hv) _))
      (v.reg.mul_mem (v.const _) (Or.inr hv))
  obtain ⟨k₀,hk,ht⟩ := u.phase.laurent u.scaledK_star hK (fun v hv => hp v hv.ge)
    (fun v hv => hp v hv.le) (fun v hv => (hi ⟨v,hv⟩).1)
  obtain ⟨g₀,hg,hs⟩ := u.phase.laurent u.scaledG_star hG (fun v hv => hq v hv.ge)
    (fun v hv => hq v hv.le) (fun v hv => (hi ⟨v,hv⟩).2)
  exact ⟨⟨k₀,ht,hk⟩,g₀,hs,hg⟩

theorem IrregularAt.guard {v : Place} (h : u.IrregularAt v) : 37*u.d₀-119 ≠ 0 := by
  rcases h.2.2 with ⟨_,he,_⟩ | ⟨_,he,_⟩ <;> norm_num [he]

end

end QS.ClockCurve.Curve
