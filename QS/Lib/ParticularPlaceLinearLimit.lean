module

public import QS.Lib.ParticularPlaceLinear
public import QS.Lib.ParticularPlaceNError
public import QS.Lib.ParticularPlaceLargeLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

public section

namespace QS.PressurePlace

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y : F} {h : Curve F k}
  {n J : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → ℂ} {A Z : ℂ}

open Face Rows Cert

theorem High.line_limits (l : High h v x p (p - x)⁻¹ 1)
    (hk : 1 < v k) (hy : v Y ≤ max (v k) (v x)) :
    ∃ A Z : ℂ, A ≠ 0 ∧ HasLimit v (k⁻¹ * x) A ∧ HasLimit v (k⁻¹ * p) (2 * A) ∧
      HasLimit v (k⁻¹ * Y) Z ∧ HasLimit v (k⁻¹ * (h.diff k / k)) A := by
  have hv := l.scale.place
  have nk := pole_ne hk
  have ns := pole_ne (l.pole.trans_eq l.same.symm)
  have he := (div_eq_one_iff_eq (ord_ne_of_pole hk)).mp l.rel.symm
  have hh : v x = v k := le_antisymm ((ord_le nk (pole_ne l.pole)).mp he.ge)
    ((ord_le (pole_ne l.pole) nk).mp he.le)
  rw [hh, max_self] at hy
  have hl : v (k⁻¹ * (p - x)) = 1 := by
    rw [map_mul, map_inv₀, l.same, hh, inv_mul_cancel₀ (v.ne_zero_iff.mpr nk)]
  obtain ⟨A, hA, na⟩ := residue_unit h hv hl
  obtain ⟨Z, hZ⟩ := h.residue hv (show v (k⁻¹ * Y) ≤ 1 by
    rw [← div_eq_inv_mul, map_div₀, div_le_one₀ (zero_lt_one.trans hk)]; exact hy)
  have hz (f : F) : (p - x)⁻¹ * f * (k⁻¹ * (p - x)) = k⁻¹ * f := by field_simp
  have hx := l.tilt.mul hA hv
  have hp := l.rate.mul hA hv
  have ht := l.vel.mul hA hv
  rw [hz, Rat.cast_one, one_mul] at hx
  rw [hz, Rat.cast_one, one_add_one_eq_two] at hp
  rw [hz, one_mul] at ht
  exact ⟨A, Z, na, hx, hp, hZ, ht⟩

theorem line_chart (hv : IsPlace v) (hk : 1 < v k)
    (hx : HasLimit v (k⁻¹ * x) A) (hp : HasLimit v (k⁻¹ * p) (2 * A))
    (hy : HasLimit v (k⁻¹ * Y) Z) (hl : HasLimit v (k⁻¹ * (h.diff k / k)) A) (c : ℕ → ℂ) :
    Chart v k⁻¹ k⁻¹ jumpW flat (jet h x p Y c) (amplitudes c 1 A (2 * A) Z A A) := by
  have nk := pole_ne hk
  have ht := limit_zero.mp (limit_inv_pole hk)
  have l := h.scale hv (inv_ne_zero nk) ht nk (ord_ne_of_pole hk) (hl.reg hv)
  have hd := h.log_inv nk hl
  rw [flat_eq]
  apply chart c l.ne l.ne ht ht <;> try simp only [zpow_zero, zpow_one, mul_one]
  · exact l
  · exact hd
  · exact hd
  · exact limit_inv_mul v nk
  · exact one_ne_zero
  · exact hx
  · exact hp
  · exact hy

theorem line_equal {R P : CPoly} {z w : ℕ → F} {a b : ℕ → ℂ}
    (l : Chart v k⁻¹ k⁻¹ jumpW flat z a) (m : Chart v k⁻¹ k⁻¹ jumpW flat w b)
    (he : good jumpW flat 6 0 R = true) (hp : good jumpW flat 7 0 P = true)
    (hz : eval z P = eval w R) : eval a (top jumpW flat 7 0 P) = 0 := by
  have h1 := l.top_limit hp
  rw [hz] at h1
  have h2 := m.weaker he
  rw [show (6 : ℤ) + 1 = 7 by decide] at h2
  exact h1.unique (limit_zero.mpr h2) l.place

theorem Face.NProjection.line (hn : NProjection h u x p Y)
    (l : ∀ c, Chart v k⁻¹ k⁻¹ jumpW flat (jet h x p Y c)
      (amplitudes c 1 A (2 * A) Z A A)) :
    eval (amplitudes u 1 A (2 * A) Z A A) lineN = 0 := by
  obtain ⟨e, R, _, _, he, hz⟩ := hn
  unfold lineN
  exact line_equal (l u) (l e) he line_n hz

theorem line_lower (l : Chart v k⁻¹ k⁻¹ jumpW flat (jet h x p Y u)
      (amplitudes u 1 A (2 * A) Z A A))
    (ha : A ≠ 0) (hn : u 2 * u 3 = 1) (hm : eval (jet h x p Y u) rowM = 0) :
    eval (amplitudes u 1 A (2 * A) Z A A) lineM = 0 := by
  apply l.vanish line_l
  apply side_rest _ _ hm
  have hm' := l.vanish line_m (by rw [clean_eval]; exact hm)
  rw [line_chief] at hm'
  let y := amplitudes u 1 A (2 * A) Z A A
  have hu : u 3 ≠ 0 := right_ne_zero_of_mul_eq_one hn
  have he := check_ok side_chief y
  change eval y sideChief = _ at he
  rw [show eval y sideChief = 0 from hm', chiefTerm, Formula.val] at he
  have hf := (mul_eq_zero.mp he.symm).resolve_left (by norm_num [y, Formula.val, amplitudes, power])
  rw [Formula.val] at hf
  have hi : chiefParam.val y = 0 := (mul_eq_zero.mp hf).resolve_left
    (by norm_num [y, Formula.val, amplitudes, power, hu, ha])
  have hI := congrArg (algebraMap ℂ F) hi
  simp only [chiefParam, Formula.val, map_add, map_mul, map_zero, map_intCast] at hI ⊢
  exact hI

end QS.PressurePlace
