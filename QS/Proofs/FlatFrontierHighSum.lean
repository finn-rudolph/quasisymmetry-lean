module

public import QS.Proofs.FlatFrontierRate
public import QS.Proofs.FlatFrontierFixedRegular
import QS.Proofs.FlatFrontierFixedFlat
import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.FlatFrontierEstimatesChart
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FinCases

/-! Pass from the three frame components at φ = 0 to all Cartesian
components at any azimuth. We can take κ = 0 with a smaller gain. -/

@[expose] public section

namespace QS.FrontierSeq

open Set FlatCollar FlatFixed FlatFrontierComponents

variable {d : FlatCollar}

noncomputable def field (d : FlatCollar) : Fin 3 → Modes :=
  ![d.fieldMode (d.frame.y d.departure), d.fieldMode (d.frame.d d.departure),
    d.fieldMode (d.frame.u d.departure)]

theorem field_bound (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n) (i : Fin 3) : d.ModeBound 1 {field d i} := by
  obtain ⟨hb,hu⟩ := FlatFixedFlat.amp_bound hC hv hj
  fin_cases i
  · exact ScalarBound.modes (f := ampField d 0) hv (hb 0)
  · exact ScalarBound.modes (f := ampField d 1) hv (hb 1)
  · exact ScalarBound.modes (f := uField d) hv hu

theorem mode_norm (hv : d.Valid) {x : ℝ} (hx : x ∈ Icc 0 d.ε) (a φ : ℝ) (n : ℤ)
    (g : E3 → ℝ) :
    ‖(merid d).mode g (d.χ (x,a,φ)) n‖ = ‖d.fieldMode g n (x,a)‖ := by
  let f (z : ℝ) := (g (d.χ (x,a,z)) : ℂ)
  have hp : Function.Periodic f (2*Real.pi) := by
    intro z
    have H := d.chart_add_two_pi hv (y := (x,a,z)) (d.mem_box_of_strip hv le_rfl ⟨hx,trivial⟩)
    simpa [f] using congrArg (fun y => (g y : ℂ)) H
  have he : (merid d).mode g (d.χ (x,a,φ)) n =
      fourierCoeffOn Real.two_pi_pos (fun z => f (z+φ)) n := by
    unfold Meridian.mode
    congr 1
    funext z
    exact congrArg (fun y => (g y : ℂ)) (FlatFixedFlat.rotate_chart hv
      ⟨(neg_nonpos.mpr hv.width.le).trans hx.1,hx.2⟩ a φ z)
  rw [he,shiftedCoeff hp,norm_mul]
  simp [Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  rfl

theorem high_sum (hC : FlatFrontierEstimates) (hv : d.Valid)
    (hj : ∀ n, HasFluxStrengthJet d.B d.X d.t₀ n)
    (ha : ∀ i, AtLevel d (field d i)) : d.HighModes := by
  have hF := (hC d hv hj).1
  obtain ⟨s,hs,L,hL⟩ := FlatFixedRegular.mode_link hv
  obtain ⟨x,hx,N,hN⟩ := rate hv hF (field_bound hC hv hj 0) (ha 0)
  obtain ⟨y,hy,M,hM⟩ := rate hv hF (field_bound hC hv hj 1) (ha 1)
  obtain ⟨z,hz,P,hP⟩ := rate hv hF (field_bound hC hv hj 2) (ha 2)
  let b := min x (min y z)
  have hb : 1 < b := lt_min hx (lt_min hy hz)
  have bx : b ≤ x := min_le_left _ _
  have byz : b ≤ min y z := min_le_right _ _
  refine ⟨b-1,by linarith,0,max N (max M P),fun m => ?_⟩
  obtain ⟨X,hX,u,hu,hX'⟩ := hN b ⟨hb,bx⟩ m
  obtain ⟨Y,hY,v,hv',hY'⟩ := hM b ⟨hb,byz.trans (min_le_left _ _)⟩ m
  obtain ⟨Z,hZ,w,hw,hZ'⟩ := hP b ⟨hb,byz.trans (min_le_right _ _)⟩ m
  refine ⟨L*(X+Y+Z),min s (min u (min v w)),⟨lt_min hs.1
    (lt_min hu.1 (lt_min hv'.1 hw.1)),(min_le_left _ _).trans hs.2⟩,?_⟩
  rintro τ ⟨ht,ht'⟩ a φ i n hn hmax
  simp only [le_min_iff] at ht'
  simp only [Nat.cast_max,max_le_iff] at hmax
  have hx' : τ ∈ Icc 0 d.ε := ⟨ht.le,ht'.1.trans hs.2⟩
  have h0 := d.F_nonneg_of_valid hv τ ⟨ht,hx'.2⟩
  have hh : d.χ (τ,a,φ) ∈ d.slab s := ⟨(τ,a,φ),⟨⟨ht.le,ht'.1⟩,trivial⟩,rfl⟩
  rw [show 1+(b-1)=b by ring,mul_assoc L,mul_assoc L]
  apply hL _ hh
  · rw [mode_norm hv hx']
    exact (hX' τ ⟨ht,ht'.2.1⟩ a n hn hmax.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity))
  · rw [mode_norm hv hx']
    exact (hY' τ ⟨ht,ht'.2.2.1⟩ a n hn hmax.2.1).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity))
  · rw [mode_norm hv hx']
    exact (hZ' τ ⟨ht,ht'.2.2.2⟩ a n hn hmax.2.2).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (by positivity))

end QS.FrontierSeq
