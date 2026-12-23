module

public import QS.Proofs.AlgFastRowsSource
public import QS.Proofs.AlgFastRowsSeed
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Only negative coefficients of C₄₃ are used. Its constant term
is free. The first two comparisons are exact. At the fourth order
the correction vanishes after one application of L. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}


open Code.Low

theorem leading_flat (w : Frame d s F) :
    Flat w (mon F 4 * w.φ (eval (extended d s) PressurePlace.Face.nLeading.poly)) :=
  polynomial w leading_weight

theorem pilot_eq (w : Frame d s F) :
    pilot w = mon F 7 * w.φ (eval (inputs d s) jet_N_0) := by
  rw [pilot,norm_eval 7 fitsN (scaled_inputs w),map_eval]
  rfl

theorem correction_eq (h : Chart d J s) (w : Frame d s F) :
    ∃ f g : F⸨X⸩, Flat w f ∧ Flat w g ∧
      pilot w + mon F 3 * f - mon F 3 * g = mon F 7 * (360 * (w.expansion h).n) := by
  refine ⟨_,_,leading_flat w,polynomial w PressurePlace.Lift.fast_degree,?_⟩
  have hu := congrArg w.φ (sub_eq_iff_eq_add.mp (source_germ h))
  rw [map_add,map_add,map_mul,map_ofNat] at hu
  have he := sub_eq_iff_eq_add.mpr hu
  rw [pilot_eq,← mul_assoc,← mon_add,← mul_assoc,← mon_add,show (3:ℤ)+4 = 7 by decide,
    ← mul_add,← mul_sub,he]
  rfl

theorem projections (h : Chart d J s) (w : Frame d s F)
    (hr : Regular (w.expansion h).n) : Projections w := by
  obtain ⟨f,g,hf,hg,he⟩ := correction_eq h w
  have hn := (Flat.int (w := w) 360).regular.mul hr
  rw [Int.cast_ofNat] at hn
  have ht (i : ℤ) (hi : i < 7) :
      (pilot w).coeff i + f.coeff (i-3) - g.coeff (i-3) = 0 := by
    have hu := congrArg (fun x : F⸨X⸩ => x.coeff i) he
    rwa [coeff_sub,coeff_add,mon_coeff,mon_coeff,mon_coeff,hn _ (by omega)] at hu
  have hs (i : ℤ) (hi : i < 3) : (pilot w).coeff i = 0 := by
    have hu := ht i (by omega)
    rwa [hf.regular _ (by omega),hg.regular _ (by omega),add_zero,sub_zero] at hu
  refine ⟨hs 1 (by decide),fun _ => hs 2 (by decide),?_⟩
  intro _ hu hx
  have hv := congrArg w.L (ht 4 (by decide))
  rwa [map_sub,map_add,map_zero,hf.fixed ⟨hu,hx⟩ _ (by decide),
    hg.fixed ⟨hu,hx⟩ _ (by decide),add_zero,sub_zero] at hv

theorem excludes (h : Chart d J s) (w : Frame d s F)
    (hr : Regular (w.expansion h).n) {O : Subalgebra ℂ F⸨X⸩}
    (ho : Angular O (w.U.coeff 1) (w.V.coeff 2) (w.U.coeff 3))
    (hv : verified = true) (hs : scalarTests = true) : False := by
  obtain ⟨ht,c,hc⟩ := scalar_third h (projections h w hr) hv hs
  exact ho.excludes ht ⟨0,c,by rw [map_zero,zero_mul,zero_add,hc]⟩

end

end QS.ParticularAlg.Fast.Rows.Bridge
