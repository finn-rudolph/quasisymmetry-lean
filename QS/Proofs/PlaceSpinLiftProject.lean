module

public import QS.Proofs.PlaceSpinLiftRow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Extracting the first integral coefficient without excluding a
3/5 term. Let E = z d/dz. The additive quotient by (E−1)F + o(z)
has basis z. Errors of order > 1/2 multiply to o(z), hence on
constants plus those errors the coefficient obeys Leibniz's rule.
All operations take place in the original germ field. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z x y : F} {h : Curve F k} {a b d : ℂ}

structure AtZero (v : Valuation F ℤᵐ⁰) (z : F) : Prop where
  place : IsPlace v
  nz : z ≠ 0
  sz : v z < 1

def High (v : Valuation F ℤᵐ⁰) (z x : F) : Prop := v x ^ 2 < v z

def Quiet (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z x : F) : Prop :=
  ∃ w, v (x - (E h z w - w)) < v z

def Proj (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z x : F) (X : Four ℂ) : Prop :=
  High v z (x - algebraMap ℂ F X.a) ∧
  Quiet h v z (x - algebraMap ℂ F X.a - algebraMap ℂ F X.d * z)

theorem E_sub (h : Curve F k) (z x y : F) :
    E h z (x-y) = E h z x - E h z y := by rw [E,E,E,h.diff_sub,sub_div]

theorem High.mono (hx : High v z x) (h : v y ≤ v x) : High v z y :=
  (pow_le_pow_left₀ zero_le h 2).trans_lt hx

theorem High.add (hx : High v z x) (hy : High v z y) : High v z (x+y) := by
  rcases v.map_add' x y with h|h
  · exact hx.mono h
  · exact hy.mono h

theorem High.mul (hx : High v z x) (hy : v y ≤ 1) : High v z (y*x) :=
  hx.mono (by rw [map_mul]; exact mul_le_of_le_one_left zero_le hy)

theorem High.prod (hx : High v z x) (hy : High v z y) : v (x*y) < v z := by
  unfold High at hx hy
  rw [map_mul]
  rcases le_total (v x) (v y) with q|q
  · exact (mul_le_mul_left q _).trans_lt (by rwa [← sq])
  · exact (mul_le_mul_right q _).trans_lt (by rwa [← sq])

theorem Quiet.small (hx : v x < v z) : Quiet h v z x :=
  ⟨0,by simpa [E,h.diff_zero] using hx⟩

theorem Quiet.add (hx : Quiet h v z x) (hy : Quiet h v z y) : Quiet h v z (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨u+w,?_⟩
  rw [E_add]
  convert v.map_add_lt hu hw using 2
  ring

theorem Quiet.scale (hx : Quiet h v z x) (hv : IsPlace v) (a : ℂ) :
    Quiet h v z (algebraMap ℂ F a*x) := by
  obtain ⟨w,hw⟩ := hx
  refine ⟨algebraMap ℂ F a*w,?_⟩
  rw [E_mul,E_const]
  convert smaller (hv.const_le a) hw using 2
  ring

namespace AtZero

variable (l : AtZero v z)
include l

theorem pos : 0 < v z := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nz)

theorem high : High v z z := by rw [High,sq]; exact mul_lt_of_lt_one_right l.pos l.sz

theorem lead (h : Curve F k) (hx : x ≠ 0) :
    HasLimit v ((E h z x - x)/x) ((ord v x : ℂ)/ord v z - 1) := by
  have he := (h.euler l.place l.nz ((ord_pos l.nz).mpr l.sz).ne' hx).2
  rw [sub_div,div_self hx,E,div_right_comm]
  exact he.sub (by simp [HasLimit])

/-- Away from order one, E−1 preserves the size. -/
theorem size (h : Curve F k) (hx : v z < v x) :
    v (E h z x - x) = v x := by
  have nx := v.ne_zero_iff.mp (l.pos.trans hx).ne'
  have hn := ((ord_pos l.nz).mpr l.sz).ne'
  have hr := (ord_lt nx l.nz).mpr hx
  have hs : (ord v x : ℂ)/ord v z - 1 ≠ 0 := by
    rw [sub_ne_zero,ne_eq,div_eq_one_iff_eq (Rat.cast_ne_zero.mpr hn)]
    exact_mod_cast hr.ne
  have he := (l.lead h nx).unit l.place hs
  rwa [map_div₀,div_eq_one_iff_eq (v.ne_zero_iff.mpr nx)] at he

theorem at_one (h : Curve F k) (hw : v x = v z) : v (E h z x - x) < v z := by
  have nx := v.ne_zero_iff.mp (hw.trans_ne (v.ne_zero_iff.mpr l.nz))
  have he := l.lead h nx
  have ho : ord v x = ord v z := by rw [ord,ord,hw]
  rw [ho,div_self (Rat.cast_ne_zero.mpr ((ord_pos l.nz).mpr l.sz).ne'),sub_self,
    limit_zero,map_div₀,hw,div_lt_one₀ l.pos] at he
  exact he

theorem unique (he : Quiet h v z (algebraMap ℂ F d * z)) : d = 0 := by
  by_contra hd
  obtain ⟨w,hw⟩ := he
  have hh : v (algebraMap ℂ F d * z) = v z := by rw [map_mul,l.place.const_eq hd,one_mul]
  have hs : v (E h z w - w) = v z := by
    rw [v.map_sub_swap] at hw
    have hu := v.map_add_eq_of_lt_right (hw.trans_eq hh.symm)
    rwa [sub_add_cancel,hh] at hu
  rcases lt_trichotomy (v w) (v z) with h1|h1|h1
  · have he := v.map_sub_lt ((E_le h l.place l.nz l.sz w).trans_lt h1) h1
    exact he.ne hs
  · exact (l.at_one h h1).ne hs
  · exact h1.ne (hs.symm.trans (l.size h h1))

private theorem reduce (h : Curve F k) (hx : v z < v x) :
    ∃ w, v (x - (E h z w - w)) < v x := by
  have nx := v.ne_zero_iff.mp (l.pos.trans hx).ne'
  let r : ℂ := (ord v x : ℂ)/ord v z - 1
  have hr : r ≠ 0 := by
    unfold r
    rw [sub_ne_zero,ne_eq,div_eq_one_iff_eq (Rat.cast_ne_zero.mpr ((ord_pos l.nz).mpr l.sz).ne')]
    exact_mod_cast ((ord_lt nx l.nz).mpr hx).ne
  refine ⟨algebraMap ℂ F r⁻¹ * x,?_⟩
  have he := smaller (l.place.const_le (-r⁻¹)) ((err nx).mp (l.lead h nx))
  have hi : algebraMap ℂ F r⁻¹ * algebraMap ℂ F r = 1 := by rw [← map_mul,inv_mul_cancel₀ hr,map_one]
  rw [E_mul,E_const,zero_mul,zero_add]
  change v (algebraMap ℂ F (-r⁻¹) * (E h z x - x - algebraMap ℂ F r * x)) < v x at he
  rw [map_neg,neg_mul,mul_sub,←mul_assoc _ (algebraMap ℂ F r),hi] at he
  convert he using 2
  ring

/-- Descend in the discrete value group. The residue at order one
is taken only after all lower errors have been removed additively. -/
theorem exists_coeff (h : Curve F k) (x : F) :
    ∃ d : ℂ, Quiet h v z (x - algebraMap ℂ F d*z) := by
  by_cases hx : v x ≤ v z
  · obtain ⟨d,hd⟩ := h.residue l.place ((show v (x/z) ≤ 1 by
      rw [map_div₀,div_le_one₀ l.pos]; exact hx))
    exact ⟨d,Quiet.small ((err l.nz).mp hd)⟩
  have hl := lt_of_not_ge hx
  obtain ⟨w,hw⟩ := l.reduce h hl
  let t := x - (E h z w - w)
  by_cases ht : v t < v z
  · exact ⟨0,w,by simpa [t] using ht⟩
  obtain ⟨d,u,hu⟩ := exists_coeff h t
  refine ⟨d,w+u,?_⟩
  rw [E_add]
  convert hu using 2
  unfold t
  ring
termination_by (WithZero.log (v x) - WithZero.log (v z)).toNat
decreasing_by
  have hn := (le_of_not_gt ht)
  have he := (WithZero.log_lt_log (l.pos.trans_le hn).ne' (l.pos.trans hl).ne').mpr hw
  have hp := (WithZero.log_le_log (v.ne_zero_iff.mpr l.nz) (l.pos.trans_le hn).ne').mpr hn
  change WithZero.log (v t) < WithZero.log (v x) at he
  unfold t at he hp
  omega

end AtZero
end
end QS.PressurePlace.LiftJet
