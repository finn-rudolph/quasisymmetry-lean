module

public import QS.Lib.ParticularPlaceCompact
import QS.Lib.MomentFieldLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The logarithmic rule at any place. The local parameter drops out
in the ratio of two logarithmic derivatives, even at ramification. -/

public section

namespace QS.PressurePlace

open MomentField
open scoped WithZero LaurentSeries

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k f g : F} {v : Valuation F ℤᵐ⁰}

private theorem log_bound {o : ℂ⸨X⸩ → ℚ} {u : ℂ⸨X⸩} {θ σ : ℚ}
    (ho : IsOrder o) (hp : IsPowerRule o D (realField F) u θ σ)
    {x : F} (hx : x ≠ 0) :
    OrdGe o (D x / (x : ℂ⸨X⸩) - (o x : ℂ⸨X⸩) * u) (-θ + σ) := by
  have hn := ne_coe hx
  have h := ho.ge_div (hp.rule x x.property hn) hn
  rw [sub_div, mul_div_cancel_right₀ _ hn] at h
  exact h.mono (by linarith)

namespace Curve

/-- Logarithmic derivatives relative to an arbitrary function with a zero
or pole. If f has order zero the residue is zero. -/
theorem euler (h : Curve F k) (hv : IsPlace v) (hg : g ≠ 0) (hgo : ord v g ≠ 0)
    (hf : f ≠ 0) :
    h.diff g ≠ 0 ∧
    HasLimit v ((h.diff f / f) / (h.diff g / g)) ((ord v f : ℂ) / (ord v g : ℂ)) := by
  let _ : CharZero ℂ⸨X⸩ := charZero_of_injective_algebraMap (algebraMap ℂ ℂ⸨X⸩).injective
  obtain ⟨o, ho, he, hC, hnt⟩ := hv.extend
  have hi : ii ∈ realField F := F.algebraMap_mem _
  obtain ⟨u, θ, σ, hp⟩ := exists_power_rule complexConst.deriv complexConst.I_sq
    complexConst.deriv_I hi h.fg h.closed k.property h.moves h.alg ho hC hnt
  have hgo' : o g ≠ 0 := (he g hg).symm ▸ hgo
  obtain ⟨hdg, hdgo⟩ := hp.ord_deriv ho hC g.property (ne_coe hg) hgo'
  have hq : OrdGe o ((o f / o g : ℚ) : ℂ⸨X⸩) 0 := by
    by_cases hz : o f / o g = 0
    · rw [hz, Rat.cast_zero]; exact OrdGe.zero _
    exact OrdGe.of_eq (IsPowerRule.ord_ratCast hC hz).2
  have hsub := ho.ge_sub (log_bound ho hp hf)
    ((ho.ge_mul hq (log_bound ho hp hg)).mono (show -θ + σ ≤ 0 + (-θ + σ) by simp))
  have hc : ((o f / o g : ℚ) : ℂ⸨X⸩) * (o g : ℂ⸨X⸩) = (o f : ℂ⸨X⸩) := by
    rw [← Rat.cast_mul, div_mul_cancel₀ _ hgo']
  rw [mul_sub, ← mul_assoc _ (o g : ℂ⸨X⸩), hc, sub_sub_sub_cancel_right] at hsub
  have hd := div_ne_zero hdg (ne_coe hg)
  have heq := ho.ge_div hsub hd
  rw [sub_div, mul_div_cancel_right₀ _ hd, ho.div hdg (ne_coe hg), hdgo] at heq
  have hb := heq.mono (show σ ≤ -θ + σ - (o g - θ - o g) by linarith)
  rw [he g hg, he f hf, Rat.cast_div] at hb
  refine ⟨fun hz => hdg (congrArg Subtype.val hz), ?_⟩
  unfold HasLimit
  rw [map_div₀, map_ratCast, map_ratCast]
  let z : F := (h.diff f / f) / (h.diff g / g) - (ord v f : F) / (ord v g : F)
  have hz : OrdGe (ord v) z σ := by
    apply (transfer_bound he).mp
    unfold z
    push_cast
    exact hb
  change v z < 1
  by_cases hz0 : z = 0
  · simp [hz0]
  exact (ord_pos hz0).mp (hp.sigma_pos.trans_le (hz.resolve_left hz0))

theorem log_le (h : Curve F k) (hv : IsPlace v) (hg : g ≠ 0) (hgo : ord v g ≠ 0) (x : F) :
    v (h.diff x) ≤ v (h.diff g / g) * v x := by
  by_cases hx : x = 0
  · simp [hx, h.diff_zero]
  obtain ⟨hd, hl⟩ := h.euler hv hg hgo hx
  have h1 := hl.reg hv
  rw [map_div₀, map_div₀, div_le_one₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (div_ne_zero hd hg))),
    div_le_iff₀ (pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hx))] at h1
  exact h1

theorem log_eq (h : Curve F k) (hv : IsPlace v) (hg : g ≠ 0) (hgo : ord v g ≠ 0)
    (hf : f ≠ 0) (hfo : ord v f ≠ 0) :
    v (h.diff f) = v (h.diff g / g) * v f := by
  obtain ⟨hd, hl⟩ := h.euler hv hg hgo hf
  have h1 := hl.unit hv (div_ne_zero (Rat.cast_ne_zero.mpr hfo) (Rat.cast_ne_zero.mpr hgo))
  rw [map_div₀, map_div₀, div_eq_one_iff_eq (v.ne_zero_iff.mpr (div_ne_zero hd hg)),
    div_eq_iff (v.ne_zero_iff.mpr hf)] at h1
  exact h1

theorem log_lt_of_reg (h : Curve F k) (hv : IsPlace v) (hg : g ≠ 0) (hgo : ord v g ≠ 0)
    (hf : v f ≤ 1) : v (h.diff f) < v (h.diff g / g) := by
  obtain ⟨a, ha⟩ := h.residue hv hf
  have hb := h.log_le hv hg hgo (f - algebraMap ℂ F a)
  rw [h.diff_sub, h.diff_const, sub_zero] at hb
  have hd := (h.euler hv hg hgo hg).1
  have hp : 0 < v (h.diff g / g) := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr (div_ne_zero hd hg))
  exact hb.trans_lt (mul_lt_of_lt_one_right hp ha)

end Curve

end QS.PressurePlace
