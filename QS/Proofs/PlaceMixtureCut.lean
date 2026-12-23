module

public import QS.Proofs.PlaceSpinLiftProject
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Projection to an arbitrary rational order. This extends the order-one projection to the two
fractional tests at spin poles. The normalizer f need only have the specified order. It need
not be an Euler eigenfunction, or even a power of the local parameter. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {r a b : ℂ}

def Cut (h : Curve F k) (v : Valuation F ℤᵐ⁰) (z f : F) (r : ℂ) (x : F) : Prop :=
  ∃ w, v (x - (E h z w - algebraMap ℂ F r * w)) < v f

structure ScaleAt (v : Valuation F ℤᵐ⁰) (z f : F) (r : ℂ) : Prop extends AtZero v z where
  nf : f ≠ 0
  ratio : r = (ord v f : ℂ) / ord v z

theorem Cut.small (hx : v x < v f) : Cut h v z f r x :=
  ⟨0,by simpa [E,h.diff_zero] using hx⟩

theorem Cut.plus (hx : Cut h v z f r x) (hy : Cut h v z f r y) : Cut h v z f r (x+y) := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨w,hw⟩ := hy
  refine ⟨u+w,?_⟩
  rw [E_add]
  convert v.map_add_lt hu hw using 2
  ring

theorem Cut.smul (hx : Cut h v z f r x) (hv : IsPlace v) (a : ℂ) :
    Cut h v z f r (algebraMap ℂ F a*x) := by
  obtain ⟨w,hw⟩ := hx
  refine ⟨algebraMap ℂ F a*w,?_⟩
  rw [E_mul,E_const]
  convert smaller (hv.const_le a) hw using 2
  ring

theorem Cut.eigen (hn : f ≠ 0) (hx : E h z x = algebraMap ℂ F a * x) (ha : a ≠ r) :
    Cut h v z f r x := by
  refine ⟨algebraMap ℂ F (a-r)⁻¹*x,?_⟩
  have eq : algebraMap ℂ F (a-r)⁻¹ * (algebraMap ℂ F a - algebraMap ℂ F r) = 1 := by
    rw [← map_sub,← map_mul,inv_mul_cancel₀ (sub_ne_zero.mpr ha),map_one]
  rw [E_mul,E_const,hx,show x - (0*x + algebraMap ℂ F (a-r)⁻¹ * (algebraMap ℂ F a * x) -
    algebraMap ℂ F r * (algebraMap ℂ F (a-r)⁻¹*x)) = 0 by linear_combination -x*eq,map_zero]
  exact pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hn)

namespace ScaleAt

variable (l : ScaleAt v z f r)
include l

theorem fp : 0 < v f := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr l.nf)

theorem lead (h : Curve F k) (hx : x ≠ 0) :
    HasLimit v ((E h z x - algebraMap ℂ F r*x)/x) ((ord v x : ℂ)/ord v z - r) := by
  rw [sub_div,mul_div_cancel_right₀ _ hx,E,div_right_comm]
  exact (h.euler l.place l.nz ((ord_pos l.nz).mpr l.sz).ne' hx).2.sub (limit_const v _)

theorem nz_diff (hx : v f < v x) : (ord v x : ℂ)/ord v z - r ≠ 0 := by
  rw [l.ratio,sub_ne_zero,ne_eq,div_left_inj₀ (Rat.cast_ne_zero.mpr
    ((ord_pos l.nz).mpr l.sz).ne')]
  exact_mod_cast ((ord_lt (v.ne_zero_iff.mp (l.fp.trans hx).ne') l.nf).mpr hx).ne

theorem unique (he : Cut h v z f r (algebraMap ℂ F a * f)) : a = 0 := by
  by_contra hd
  obtain ⟨w,hw⟩ := he
  have hh : v (algebraMap ℂ F a * f) = v f := by rw [map_mul,l.place.const_eq hd,one_mul]
  have hs : v (E h z w - algebraMap ℂ F r*w) = v f := by
    rw [v.map_sub_swap] at hw
    have hu := v.map_add_eq_of_lt_right (hw.trans_eq hh.symm)
    rwa [sub_add_cancel,hh] at hu
  rcases lt_trichotomy (v w) (v f) with h1|h1|h1
  · exact (v.map_sub_lt ((E_le h l.place l.nz l.sz w).trans_lt h1)
      (smaller (l.place.const_le r) h1)).ne hs
  · have hn := v.ne_zero_iff.mp (h1.trans_ne (v.ne_zero_iff.mpr l.nf))
    have hu := l.lead h hn
    have ho : ord v w = ord v f := by rw [ord,ord,h1]
    rw [ho,← l.ratio,sub_self,limit_zero,map_div₀,h1,div_lt_one₀ l.fp] at hu
    exact hu.ne hs
  · have hn := v.ne_zero_iff.mp (l.fp.trans h1).ne'
    have hu := (l.lead h hn).unit l.place (l.nz_diff h1)
    rw [map_div₀,div_eq_one_iff_eq (v.ne_zero_iff.mpr hn),hs] at hu
    exact h1.ne hu

theorem exists_coeff (h : Curve F k) (x : F) :
    ∃ d : ℂ, Cut h v z f r (x - algebraMap ℂ F d*f) := by
  by_cases hx : v x ≤ v f
  · obtain ⟨d,hd⟩ := h.residue l.place ((show v (x/f) ≤ 1 by
      rw [map_div₀,div_le_one₀ l.fp]; exact hx))
    exact ⟨d,Cut.small ((err l.nf).mp hd)⟩
  have hl := lt_of_not_ge hx
  have nx := v.ne_zero_iff.mp (l.fp.trans hl).ne'
  let a := (ord v x : ℂ)/ord v z - r
  let w := algebraMap ℂ F a⁻¹ * x
  let t := x - (E h z w - algebraMap ℂ F r*w)
  have ht : v t < v x := by
    have he := smaller (l.place.const_le (-a⁻¹)) ((err nx).mp (l.lead h nx))
    have hi : algebraMap ℂ F a⁻¹ * algebraMap ℂ F a = 1 := by
      rw [← map_mul,inv_mul_cancel₀ (l.nz_diff hl),map_one]
    change v (algebraMap ℂ F (-a⁻¹) * (E h z x - algebraMap ℂ F r*x -
      algebraMap ℂ F a*x)) < v x at he
    rw [map_neg,neg_mul,mul_sub,←mul_assoc _ (algebraMap ℂ F a),hi] at he
    convert he using 2
    unfold t w
    rw [E_mul,E_const]
    ring
  by_cases ht' : v t < v f
  · exact ⟨0,w,by simpa [t] using ht'⟩
  obtain ⟨d,u,hu⟩ := exists_coeff h t
  refine ⟨d,w+u,?_⟩
  rw [E_add]
  convert hu using 2
  unfold t
  ring
termination_by (WithZero.log (v x) - WithZero.log (v f)).toNat
decreasing_by
  have hn := le_of_not_gt ht'
  have he := (WithZero.log_lt_log (l.fp.trans_le hn).ne' (l.fp.trans hl).ne').mpr ht
  have hp := (WithZero.log_le_log (v.ne_zero_iff.mpr l.nf) (l.fp.trans_le hn).ne').mpr hn
  change WithZero.log (v t) < WithZero.log (v x) at he
  unfold t w a at he hp
  omega

end ScaleAt
end
end QS.PressurePlace.LiftJet
