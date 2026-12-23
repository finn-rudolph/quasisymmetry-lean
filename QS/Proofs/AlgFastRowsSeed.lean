module

public import QS.Proofs.AlgFastRowsSpin
public import QS.Proofs.AlgFastRowsHigh
import Mathlib.Tactic.Ring

/-! Combine 2M₄ − 3Q₃ in packed scales. This removes V₃ and
gives a scalar remainder plus a nonzero multiple of A Z. Back
substitution in Q₃ and then C₄ completes the input to the high part. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}


theorem scalar_z (h : Tests w) (g : LowData w) (hc : momentTest = true)
    (ht : point w 4 ∈ ground F) (hx : point w 39 ∈ ground F)
    (hx' : point w 42 ∈ ground F) : point w 40 ∈ ground F := by
  have he := minus_val (zero_mul_val (at_row h.moment) (const 2))
    (zero_mul_val (at_row (h.radial 3 (by decide))) (const 3))
  rw [sub_zero] at he
  have hm := (((Known.start g).cons hx').cons hx).cons ht
  have hv := hm.scaled (killed g.vanish he) ((var _ 1).mul (var _ 40)) hc (by decide)
  simpa only [mul_div_cancel_left₀ _ g.ne] using div_mem hv (scalar_iff.mpr g.tilt)

theorem scalar_h (h : Tests w) (g : LowData w) (hc : spinH = true)
    (km : Known w (4::39::40::42::43::53::profiles)) : Scalar (w.L (w.U.coeff 4)) := by
  have he := km.scaled (killed g.vanish (at_row (h.spin 4 (by decide))))
    (quad_val w (j := 56) (by decide) 3 1) hc (by decide)
  have hn := end_diff (w.nil 4).2.2
  exact scalar_iff.mp (unshift_ground (w := w) hn (by decide : (1:ℤ) ≠ 0)
    (unshift_ground (w := w) (hn.shifted 1) (by decide : (3:ℤ) ≠ 0) he))

theorem seed {J : Set ℝ} (hc : Chart p J s) (h : Tests w)
    (hv : verified = true) (hs : scalarTests = true) : Seed w := by
  simp only [scalarTests,Bool.and_eq_true] at hs
  obtain ⟨⟨⟨⟨hs,hx⟩,hm⟩,hv3⟩,hh⟩ := hs
  have g := low_data hc h hv
  obtain ⟨ht,hr⟩ := scalar_spin hc h g hs
  obtain ⟨hx,hx'⟩ := scalar_x3 h g hx
  have hz := scalar_z h g hm ht hx hx'
  have kv := ((((Known.start g).cons hx').cons hz).cons hx).cons ht
  have hy := kv.scaled (killed g.vanish (at_row (h.radial 3 (by decide))))
    (var _ 43) hv3 (by decide)
  exact ⟨g.tilt,g.ne,g.speed,scalar_iff.mp ht,scalar_iff.mp hz,scalar_iff.mp hr,
    scalar_h h g hh (((((((Known.start g).cons hr).cons hy).cons hx').cons hz).cons hx).cons ht)⟩

theorem scalar_third {J : Set ℝ} (hc : Chart p J s) (h : Projections w)
    (hv : verified = true) (hs : scalarTests = true) :
    Scalar (w.U.coeff 1) ∧ Scalar (w.U.coeff 3) := by
  have he := seed hc (tests hc h) hv hs
  exact ⟨he.spin,third hc he⟩

end

end QS.ParticularAlg.Fast.Rows.Code.Low
