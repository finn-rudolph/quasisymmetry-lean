module

public import QS.Proofs.ParticularAlgRadial
public import QS.Proofs.ParticularAlgSurface

/-! The moving, positive-norm part of `ParticularAlgebraicity`. Work at a fixed
center. The Fourier hypothesis supplies the pole estimate used by the
angular exclusion and by the radial argument. -/

@[expose] public section

namespace QS.ParticularAlg

open Pressure LaurentSeries Polynomial

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

/-- The independent tilt test, after both components have become
algebraic. The Fourier hypothesis is no longer needed. -/
theorem tilt_of_components (h : Chart d J s)
    (hG : taylorAt d.Gc s ∈ alg (taylorAt d.k s))
    (hp : taylorAt d.pD s ∈ alg (taylorAt d.k s)) :
    taylorAt d.x s ∈ alg (taylorAt d.k s) := by
  have hk := taylor_transcendental h.connected h.center h.analytic.1
    (moves_of_rate h.regular h.center (h.moving s h.center))
  have hT : taylorAt d.Yc s ∈ alg (taylorAt d.k s) := by
    apply sq_mem
    rw [taylor_Gc h.regular h.center] at hG
    simpa using sub_mem hG (pow_mem hp 2)
  have hn : Tilt.norm (taylorAt d.pD s) (taylorAt d.Yc s) ≠ 0 := by
    rw [Tilt.norm, ← taylor_Gc h.regular h.center]
    exact taylor_ne_zero (h.positive s h.center).ne'
  obtain ⟨hQ, hC⟩ := lift_rows h.regular h.center h.particular h.rows
  exact Tilt.independent (c := constants d s) (n := frequency d) hk
    ⟨(d.profiles.n : ℂ), Complex.ofReal_ne_zero.mpr h.regular.transverse, rfl⟩
    (taylor_real _ _) (taylor_real _ _) (taylor_real _ _) (taylor_real _ _)
    (fun _ => rfl) hn hp hT (taylor_k_rate h.regular h.center)
    (taylor_x_rate h.regular (PressureRowModel.ratesOn_of_riccatiOn h.regular h.rows.1) h.center)
    hQ hC

theorem regular_algebraic (h : Chart d J s)
    (hf : IsTrigOn (Pressure.C (d.without 3) 4 3) J) : d.LowerAlgebraicAt s := by
  obtain ⟨a, w, hw, ha, he⟩ := spectrum_of_trig h.regular.isOpen h.center hf
  change a.value = residual d s at he
  have hv : PoleBound (residual d s) := he ▸ Spectrum.poleBound hw ha
  have hG := norm_algebraic h hv
  have hp := radial_of_norm h hv hG
  exact lower_of_three h.regular h.center hG hp (tilt_of_components h hG hp)

end

end QS.ParticularAlg
