module

public import QS.Lib.ParticularPlaceLinearLimit
public import QS.Lib.ParticularPlaceLinearMiddle
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {A : ℂ}

open Face Rows Cert

theorem line_bounded (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v (k⁻¹ * x) A) (hp : HasLimit v (k⁻¹ * p) (2 * A))
    (hy : HasLimit v (k⁻¹ * Y) 0) (hl : HasLimit v (k⁻¹ * (h.diff k / k)) A)
    (ha : A ≠ 0) (hn : u 2 * u 3 = 1) (hg : A ^ 2 = -1 / 9 ∨ A ^ 2 = 5 / 583)
    (hq : eval (amplitudes u 1 A (2 * A) 0 A A) (top jumpW flat 4 0 rowQ) = 0)
    (hc : CIdentity h u x p Y) : v Y ≤ 1 := by
  by_contra! hY
  have nk := pole_ne hk
  have ny := pole_ne hY
  have hd := (ord_neg nk).mpr hk
  let c := ord v Y / ord v k
  have hc' : 0 < c := div_pos_of_neg_of_neg ((ord_neg ny).mpr hY) hd
  have hs := limit_zero.mp hy
  rw [← div_eq_inv_mul] at hs
  have h1 : c < 1 := by
    rw [map_div₀, div_lt_one₀ (zero_lt_one.trans hk)] at hs
    rwa [show c = ord v Y / ord v k from rfl, div_lt_iff_of_neg hd, one_mul, ord_lt nk ny]
  have ht := limit_zero.mp (limit_inv_pole hk)
  have l := h.scale hv (inv_ne_zero nk) ht nk hd.ne (hl.reg hv)
  have he : Y⁻¹ * (Y / k) = k⁻¹ := by field_simp
  obtain ⟨nd, hz⟩ := h.euler hv nk hd.ne ny
  have hh := hl.mul hz hv
  rw [mul_assoc, mul_div_cancel₀ _ (div_ne_zero nd nk), ← Rat.cast_div] at hh
  have L : Chart v Y⁻¹ (Y / k) jumpW middleW (jet h x p Y u)
      (amplitudes u 1 A (2 * A) 1 A (A * (c : ℂ))) := by
    apply chart u (inv_ne_zero ny) (div_ne_zero ny nk) (limit_zero.mp (limit_inv_pole hY)) hs <;>
      try simp only [zpow_zero, zpow_one, mul_one, he]
    · exact l
    · exact h.log_inv nk hl
    · exact h.log_inv ny hh
    · exact limit_inv_mul v nk
    · exact one_ne_zero
    · exact hx
    · exact hp
    · exact limit_inv_mul v ny
  exact mid_value hc' h1 ha hn hg hq (L.vanish line_c hc)

theorem High.line_list (l : High h v x p (p - x)⁻¹ 1) (hk : 1 < v k)
    (hy : v Y ≤ max (v k) (v x))
    (hq : eval (jet h x p Y u) rowQ = 0) (hc : CIdentity h u x p Y)
    (hm : eval (jet h x p Y u) rowM = 0) (hn : u 2 * u 3 = 1)
    (hN : NProjection h u x p Y) :
    ∃ A Z : ℂ, HasLimit v (k⁻¹ * x) A ∧ HasLimit v (k⁻¹ * Y) Z ∧
      ((Z = 0 ∧ v Y ≤ 1 ∧ (A ^ 2 = -1 / 9 ∨ A ^ 2 = 5 / 583)) ∨
      (4 * A ^ 2 + Z ^ 2 = 29 / 16 ∧ A ^ 2 = -3711 / 57904)) := by
  obtain ⟨A, Z, ha, hx, hp, hY, hl⟩ := l.line_limits hk hy
  have L := line_chart l.scale.place hk hx hp hY hl
  have hq' := (L u).vanish line_q hq
  have hc' := (L u).vanish jump_c_bound hc
  have hs := line_eval _ (hN.line L) (line_lower (L u) ha hn hm)
  refine ⟨A, Z, hx, hY, ?_⟩
  rcases line_options ha hn hq' hc' hs with ⟨rfl, hg⟩ | h'
  · exact .inl ⟨rfl, line_bounded l.scale.place hk hx hp hY hl ha hn hg hq' hc, hg⟩
  exact .inr h'

end QS.PressurePlace
