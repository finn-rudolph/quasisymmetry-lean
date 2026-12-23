module

public import QS.Proofs.ParticularAlgChart
public import QS.Lib.ParticularAlgFiber
public import QS.Lib.ParticularAlgJoint
public import QS.Lib.ParticularAlgBoundary
public import QS.Proofs.ParticularAlgNorm
public import QS.Lib.ParticularAlgFreeBound
public import QS.Lib.ParticularAlgEqualEnd
public import QS.Proofs.AlgSignedLimitExtract
public import QS.Proofs.AlgSignedLimitInput
public import QS.Proofs.AlgSignedLimitImpossible
import Mathlib.Tactic.Ring

/-! The prescribed norm and the signed endpoints. The geometric inputs below concern a chosen pole
over generic k, before matching it to Q₂ and C₃₂. -/

@[expose] public section

namespace QS.ParticularAlg

open Pressure Speed TaylorField LaurentSeries

noncomputable section

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

/-- The germ data with the norm prescribed, before the infinite-place test. -/
def Conic (d : PressureData) (s : ℝ) :=
  let c := constants d s
  Prescribed (taylorAt d.k s) (frequency d) (taylorAt d.x s) (taylorAt d.pD s)
    (taylorAt d.Yc s) (param c 35) (param c 26) (param c 37) (Tilt.profile c) (fprof c)

theorem Chart.conic (h : Chart d J s) (hG : taylorAt d.Gc s ∈ alg (taylorAt d.k s))
    (hp : taylorAt d.pD s ∉ alg (taylorAt d.k s)) : Conic d s := by
  have hk := taylor_transcendental h.connected h.center h.analytic.1
    (moves_of_rate h.regular h.center (h.moving s h.center))
  have hg := taylor_ne_zero (h.positive s h.center).ne'
  rw [taylor_Gc h.regular h.center] at hG hg
  have hd := taylor_k_rate h.regular h.center
  have hn := h.regular.transverse
  have hm := h.particular 1 1 (by decide) (by exact ⟨by decide, by decide, rfl⟩)
  have hc := hm s h.center
  have ha : constants d s 19 = 0 := by
    change (d.modes.a 1 1 s : ℂ) = 0
    rw [hc.1, Complex.ofReal_zero]
  have hb : constants d s 20 = 0 := by
    change (d.modes.b 1 1 s : ℂ) = 0
    rw [hc.2, Complex.ofReal_zero]
  have hs : taylorAt d.pD s - taylorAt d.x s ≠ 0 := by
    intro he
    rw [he, mul_zero, ← taylor_deriv] at hd
    exact taylor_ne_zero (h.moving s h.center) hd
  have hn' : frequency d ≠ 0 := (map_ne_zero (algebraMap ℂ Germ)).mpr (Complex.ofReal_ne_zero.mpr hn)
  exact ⟨hk, hn', const_mem _ _, hG, hg, hp, hs, hd, taylor_x_rate h.regular
    (PressureRowModel.ratesOn_of_riccatiOn h.regular h.rows.1) h.center,
    of_row ha hb (lift_rows h.regular h.center h.particular h.rows).1⟩

theorem realConstant (a : ℝ) : RealConst (algebraMap ℂ Germ (a : ℂ)) := by
  refine ⟨Fixed.scalar _, ?_⟩
  rw [LaurentSeries.algebraMap_apply]
  ext m
  simp [laurentConj, coeff_laurentMap, HahnSeries.C, HahnSeries.coeff_single, Complex.ext_iff]
  split <;> simp

def ForcedAt (d : PressureData) (s : ℝ) (H : Germ) :=
  let c := constants d s
  Forced (taylorAt d.k s) (frequency d) (taylorAt d.x s) (taylorAt d.pD s)
    (taylorAt d.Yc s) (param c 35) (param c 26) (param c 37) (Tilt.profile c) (fprof c) H

theorem Conic.forced (w : Conic d s) {H : Germ} (hh : RealConst H)
    (he : taylorAt d.Gc s = H - (taylorAt d.k s)^2/4) (h : Chart d J s) :
    ForcedAt d s H := by
  let c := constants d s
  have hr (i : ℕ) : RealConst (param c i) :=
    realConstant (PressureRowModel.vars (Rows.auxData d) i s)
  rw [taylor_Gc h.regular h.center] at he
  refine ⟨w, realConstant _, hr 35, hr 26, hr 37, ?_, ?_, hh, he⟩
  · exact ⟨Tilt.profile_deriv _ c, Tilt.profile_real _ (fun _ => rfl)⟩
  · unfold fprof
    have ho : Fixed (-1) := by simp [Fixed]
    exact ⟨((ho.add ((fixed_num 2).mul (hr 25).fixed)).sub
      ((fixed_num 4).mul (hr 27).fixed)).sub (hr 37).fixed,
      by simp only [map_sub, map_add, map_neg, map_one, map_mul, map_ofNat]; rw [
        (hr 25).real, (hr 27).real, (hr 37).real]⟩

def AtPole (d : PressureData) (s : ℝ) (v : ValuationSubring Germ) :=
  FiberPole (taylorAt d.k s) (taylorAt d.x s) (taylorAt d.pD s) v

/-- The transported endpoint tests at `k = ∞`. The leading limits are `g → −1/4` and the sign of
`−w`. The first variation of the polynomial rows eliminates the exceptional directions. -/
theorem signed_limits (h : Chart d J s) (hv : PoleBound (residual d s))
    (w : Conic d s) : Signed.limit d s := by
  -- The first variation removes the exceptional directions using C and M alone.
  clear hv
  have hw : ConicEnd.Branch (constants d s) (taylorAt d.k s) (frequency d)
      (taylorAt d.x s) (taylorAt d.pD s) (taylorAt d.Yc s) := w
  rcases ConicEnd.split_A hw with he | ⟨U,H,hD⟩
  · rw [Signed.limit,taylor_Gc h.regular h.center]
    exact he
  have h₀ : constants d s 19 = 0 := by
    have hm := h.particular 1 1 (by decide) (by exact ⟨by decide, by decide, rfl⟩)
    change (d.modes.a 1 1 s : ℂ) = 0
    rw [(hm s h.center).1, Complex.ofReal_zero]
  have hC := (lift_rows h.regular h.center h.particular h.rows).2
  have hM := taylor_of_input_zero (Rows.auxRegular h.regular) h.center Rows.M_slots
    (lift_spec h.regular h.center h.particular) (fun _ => Rows.reduced_M h.regular h.rows)
  obtain ⟨F,_,_,K,E,o,G,a,b,v,r,d₀,c,hs⟩ :=
    ConicEnd.extract hD h₀ (ConicEnd.positive h hD.hk.ne_zero) hC hM
  exact (ConicEnd.impossible hs).elim

/-- Equal orders are excluded by comparing two scalings of C₃₂. -/
theorem signed_equal (h : Chart d J s)
    {H : Germ} (w : ForcedAt d s H) {v : ValuationSubring Germ}
    (hp : AtPole d s v) (hl : 1 < v.valuation (taylorAt d.pD s))
    (ha : IsAlgebraic (Signed.extended (taylorAt d.k s) (taylorAt d.x s)) (taylorAt d.pD s))
    (he : v.valuation (taylorAt d.x s) = v.valuation (taylorAt d.pD s)) : False := by
  obtain ⟨j,hs,ht⟩ := Signed.sign_at_pole hp.toPole hl (Forced.toPrescribed w).hG
  have hh : H ≠ 0 := by
    have he := Forced.G w
    rw [Tilt.norm,← taylor_Gc h.regular h.center] at he
    have hn := Signed.offset_ne h
    rw [Signed.offset,he,sub_add_cancel] at hn
    exact hn
  have hC := (lift_rows h.regular h.center h.particular h.rows).2
  exact Equal.impossible (c := constants d s) (j := j)
    ⟨hp.toPole,hs,hl,he,ht,ha⟩ w hC rfl rfl rfl hh

theorem signed_sizes (h : Chart d J s)
    {H : Germ} (w : ForcedAt d s H) {v : ValuationSubring Germ}
    (hp : AtPole d s v) (hl : 1 < v.valuation (taylorAt d.pD s)) :
    Near v.valuation (taylorAt d.x s*(taylorAt d.pD s)⁻¹) 0 ∧
      v.valuation (Joint.spin (taylorAt d.pD s) (taylorAt d.Yc s) * (taylorAt d.pD s)⁻¹) ≤ 1 := by
  have hM := taylor_of_input_zero (Rows.auxRegular h.regular) h.center Rows.M_slots
    (lift_spec h.regular h.center h.particular) (fun _ => Rows.reduced_M h.regular h.rows)
  by_cases ha : IsAlgebraic (Signed.extended (taylorAt d.k s) (taylorAt d.x s)) (taylorAt d.pD s)
  · have hs := Signed.Stretch.no_faster (c := constants d s) w hp.toPole hl ha hM
    have hh := hs.lt_of_ne (signed_equal h w hp hl ha)
    have hx : Near v.valuation (taylorAt d.x s*(taylorAt d.pD s)⁻¹) 0 := by
      apply Near.zero
      rw [map_mul,map_inv₀,← div_eq_mul_inv]
      exact (div_lt_one₀ (zero_lt_one.trans hl)).mpr hh
    exact ⟨hx,Signed.dependent_bound w hp.toPole hl ha hx⟩
  have hC := (lift_rows h.regular h.center h.particular h.rows).2
  exact Signed.independent (c := constants d s) w hp.toPole ha hl
    (Signed.at_cube hp ha) hC hM

theorem signed_endpoint (h : Chart d J s) (hv : PoleBound (residual d s))
    (w : Conic d s) {v : ValuationSubring Germ} (hp : AtPole d s v) :
    ∃ H : Germ, RealConst H ∧ H ≠ 0 ∧
      taylorAt d.Gc s = H - (taylorAt d.k s)^2/4 ∧
      v.valuation (taylorAt d.pD s) ≤ 1 := by
  have hg := Prescribed.hG w
  rw [Tilt.norm, ← taylor_Gc h.regular h.center] at hg
  have hh := Signed.norm_forced h (Prescribed.hk w).ne_zero (Prescribed.hs w) hg
    (signed_limits h hv w)
  have he : taylorAt d.Gc s = Signed.offset d s - (taylorAt d.k s)^2/4 := by
    rw [Signed.offset,add_sub_cancel_right]
  refine ⟨_,hh,Signed.offset_ne h,he,?_⟩
  by_contra! hl
  have hr := w.forced hh he h
  obtain ⟨hx,hb⟩ := signed_sizes h hr hp hl
  obtain ⟨j,hs,ht⟩ := Signed.sign_at_pole hp.toPole hl (Prescribed.hG w)
  have hC := (lift_rows h.regular h.center h.particular h.rows).2
  have hM := taylor_of_input_zero (Rows.auxRegular h.regular) h.center Rows.M_slots
    (lift_spec h.regular h.center h.particular) (fun _ => Rows.reduced_M h.regular h.rows)
  exact Signed.joint_false (c := constants d s) ⟨hp.toPole,hs,hl,hx,ht,hb⟩ hr
    (Signed.offset_ne h) hC hM

/-- The boundary calculation at a tilt pole with finite components, up to constancy of the polar
coordinate. -/
theorem finite_endpoint (h : Chart d J s) {H : Germ} (w : ForcedAt d s H)
    (hH : H ≠ 0) {v : ValuationSubring Germ}
    (hp : Pole (taylorAt d.k s) (taylorAt d.x s) v)
    (ha : IsAlgebraic (fiberBase (taylorAt d.k s) (taylorAt d.x s) (taylorAt d.pD s))
      (taylorAt d.x s)) (hb : v.valuation (taylorAt d.pD s) ≤ 1) :
    ∃ j F, Horizon (taylorAt d.k s) (frequency d) (taylorAt d.pD s)
      (taylorAt d.Yc s) (taylorAt d.x s) j F v := by
  have hC := (lift_rows h.regular h.center h.particular h.rows).2
  have hM := taylor_of_input_zero (Rows.auxRegular h.regular) h.center Rows.M_slots
    (lift_spec h.regular h.center h.particular) (fun _ => Rows.reduced_M h.regular h.rows)
  exact EndPoint.endpoint w hp hb ha hH (c := constants d s) hC hM

theorem radial_of_norm (h : Chart d J s) (hv : PoleBound (residual d s))
    (hG : taylorAt d.Gc s ∈ alg (taylorAt d.k s)) :
    taylorAt d.pD s ∈ alg (taylorAt d.k s) := by
  by_contra hp
  have w := h.conic hG hp
  obtain ⟨v, hvp⟩ := Prescribed.fiber w
  obtain ⟨H, hh, hn, he, hc⟩ := signed_endpoint h hv w hvp
  have hr := w.forced hh he h
  have ha := hvp.branch.resolve_right (fun ht =>
    (not_lt.mpr hc) (ht.symm ▸ one_lt_pow₀ hvp.large (by decide : (3:ℕ) ≠ 0)))
  obtain ⟨j, F, hm⟩ := finite_endpoint h hr hn hvp.toPole ha hc
  exact Forced.incompatible hr hvp.toPole hm

end

end QS.ParticularAlg
