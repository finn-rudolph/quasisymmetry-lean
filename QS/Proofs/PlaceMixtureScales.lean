module

public import QS.Proofs.PlaceMixtureCross
public import QS.Proofs.PlaceSpinLiftStep
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two cross-term projections on actual error scales. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y u w : F} {h : Curve F k} {r s μ ν : ℂ} {X Y : Four ℂ}

theorem Step.fifths (l : Step v z w 0 (3/5) 0) (h : Curve F k) :
    Cross.Scales h v z 0 w (w*w) (3/5) (6/5) 0 1 := by
  have hn := mul_ne_zero l.nf l.nf
  have hp := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hn)
  have he : v (w*w) < v w := by rw [map_mul]; exact mul_lt_of_lt_one_right l.fp l.st
  refine ⟨⟨⟨l.place,l.nz,l.sz⟩,hn,?_⟩,by norm_num,by simp,l.st,by simpa using l.fp,
    by simp [E,h.diff_zero],?_,by simp,le_rfl, Cut.small ?_, Cut.small ?_, Cut.small ?_⟩
  · rw [(ord_isOrder v).mul w w l.nf l.nf,Rat.cast_add,add_div,← Rat.cast_div,← l.ratio]
    norm_num
  · simpa using l.ef h
  all_goals simpa using hp

theorem Step.halves (l : Step v z w 1 (3/2) 0) (h : Curve F k) :
    Cross.Scales h v z z w (z*w) (3/2) (5/2) 1 0 := by
  have hn := mul_ne_zero l.nz l.nf
  have hp := pos_iff_ne_zero.mpr (v.ne_zero_iff.mpr hn)
  have hs : v w < v z := by simpa using l.sf
  have he : v (w*w) < v (z*w) := by
    rw [map_mul,map_mul]
    exact mul_lt_mul_of_pos_right hs l.fp
  refine ⟨⟨⟨l.place,l.nz,l.sz⟩,hn,?_⟩,by norm_num,l.sz,l.st,?_,l.ez h,?_,le_rfl,
    he.le,?_,Cut.small ?_,Cut.small ?_⟩
  · rw [(ord_isOrder v).mul z w l.nz l.nf,Rat.cast_add,add_div,div_self
      (Rat.cast_ne_zero.mpr ((ord_pos l.nz).mpr l.sz).ne'),← Rat.cast_div,← l.ratio]
    norm_num
  · have hh := l.limit
    rw [limit_zero,map_div₀,div_lt_one₀ l.fp] at hh
    simpa [sq] using hh
  · simpa using l.ef h
  · apply Cut.eigen hn (a := 2) _ (by norm_num)
    rw [E_mul,l.ez h,map_ofNat,two_mul]
  · simpa using hp
  · simpa using he

theorem Cross.Scales.short (l : Cross.Scales h v z u w f s r μ ν)
    (hz : v (z^4) < v f) (hw : v (z^4) < v w) :
    Spec.Short z (Cross.Test h v z u w f r) := by
  intro i hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ i by omega)
  simp only [Cross.Test,Four.scalar,pow_add,mul_comm (z^4),map_zero,zero_mul,add_zero,sub_zero]
  exact ⟨smaller (reg_pow l.sz.le _) hw, Cut.small (smaller (reg_pow l.sz.le _) hz)⟩

end
end QS.PressurePlace.LiftJet
