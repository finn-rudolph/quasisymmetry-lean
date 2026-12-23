module

public import QS.Lib.ClockCurveExclusionUnitBounds
import QS.Lib.ActiveClockFieldInfinity
import QS.Lib.ActiveClockFieldRecovery
import Mathlib.Tactic.NormNum

/-! When curvature is a unit, use the three leading forms of `ActiveClockField`. The regular ring
here uses only the algebraic phase field. -/

public section

namespace QS.ClockCurve.Curve.EndPlace

open Pressure LaurentSeries ActiveClock MomentField Cert

variable {u : Curve} (v : EndPlace u) {t : ℚ}

theorem early_strict (hv : v.o u.k = 0) (ht : t < 0) (hx : OrdGe v.o u.x t)
    (ha : OrdGe v.o (jetVars u.d u.s 19) (5 * t)) (hb : OrdGe v.o (jetVars u.d u.s 22) (9 * t)) :
    Higher v.o u.x t ∧ Higher v.o (jetVars u.d u.s 19) (5 * t) ∧
      Higher v.o (jetVars u.d u.s 22) (9 * t) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  have he := pilot_equations u.hr u.hs (pilot_of_active u.hc u.hs u.le_four u.active)
    u.two_le u.rows
  let a := jetVars u.d u.s 19
  have hm := v.pilot_bounds hv ht hx ha hb
  have h1 : Higher v.o (jetVars u.d u.s 22) (9 * t) := by
    have hC := v.form_higher ht (fun i => Initial.refl (hm i)) Form.check_column he.c32
    rw [Form.column_val, Nat.cast_ofNat] at hC
    have hn' : (-12 : Ser) ≠ 0 := by norm_num
    exact Higher.cancel v.law hn' (by simpa only [map_neg, map_ofNat] using v.trivial (-12) (by norm_num)) hC
  have hf := v.face_initial hv ht hx h1 hm
  have h2 := v.form_higher ht hf Form.check_second he.q2
  have h3 := v.form_higher ht hf Form.check_third he.q3
  have h₁ : face u.d u.s 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
  have h₃ : face u.d u.s 3 = (c u.n)⁻¹ := jet_n_inv u.d u.s
  have h₂ : face u.d u.s 2 = c u.n := taylor_const u.d.profiles.n u.s
  rw [Form.second_val (x := u.x) (a := a) u.nk u.cn h₁ h₂ rfl rfl rfl rfl, Nat.cast_ofNat] at h2
  rw [Form.third_val (x := u.x) (a := a) u.nk u.cn rfl h₁ h₂ h₃ rfl rfl rfl rfl rfl,
    Nat.cast_ofNat] at h3
  have hB0 := div_ne_zero (pow_ne_zero 4 u.nk) (pow_ne_zero 2 u.cn)
  have hB : v.o (u.k ^ 4 / c u.n ^ 2) = 0 := by
    rw [v.law.div (pow_ne_zero 4 u.nk) (pow_ne_zero 2 u.cn), v.law.pow u.nk, v.law.pow u.cn,
      hv, v.ord_n, mul_zero, mul_zero, sub_zero]
  have hM0 : 3 / (2 * u.k ^ 2) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero two_ne (pow_ne_zero _ u.nk))
  have hM : v.o (3 / (2 * u.k ^ 2)) = 0 := by
    have h : v.o 3 = 0 := by simpa only [map_ofNat] using v.trivial 3 (by norm_num)
    rw [v.law.div (by norm_num) (mul_ne_zero two_ne (pow_ne_zero _ u.nk)),
      v.law.mul _ _ two_ne (pow_ne_zero _ u.nk), v.law.pow u.nk, hv, h, v.ord_two]
    norm_num
  obtain ⟨hx', ha'⟩ := dominant_strict v.law two_ne v.ord_two hB0 hB hx h2
    (Higher.cancel v.law hM0 hM h3)
  exact ⟨hx', ha', h1⟩

theorem early (hv : v.o u.k = 0) :
    OrdGe v.o u.x 0 ∧ OrdGe v.o (jetVars u.d u.s 19) 0 ∧ OrdGe v.o (jetVars u.d u.s 22) 0 :=
  no_poles (fun _ => v.early_strict hv)

theorem state_regular (hv : v.o u.k = 0) (hx : OrdGe v.o u.x 0) :
    taylorAt u.d.σ u.s ∈ v.ring ∧ taylorAt u.d.τ u.s ∈ v.ring := by
  have hσ : taylorAt u.d.σ u.s ∈ v.ring := by
    have hs : u.x ∈ v.ring := ⟨u.state.2.2.2.1, hx⟩
    have hm := div_scalar_mem hs (-u.n)
    rw [x, x_eq, map_neg] at hm
    change -c u.n * taylorAt u.d.σ u.s / -c u.n ∈ v.ring at hm
    rw [mul_div_cancel_left₀ _ (neg_ne_zero.mpr u.cn)] at hm
    exact hm
  have he := riccati u.hr u.hs u.rows
  rw [← eq_sub_iff_add_eq, ← eq_sub_iff_add_eq] at he
  have hk : u.k ∈ v.ring := ⟨u.state.1, OrdGe.of_eq hv⟩
  have hki : u.k⁻¹ ∈ v.ring := ⟨inv_mem u.state.1, v.inv_mem hv.le⟩
  have hki₂ : (u.k ^ 2)⁻¹ ∈ v.ring := by rw [← inv_pow]; exact pow_mem hki 2
  have hmt : 2 * taylorAt u.d.τ u.s ∈ v.ring := by
    rw [he]
    exact v.ring.sub_mem (v.ring.sub_mem (v.ring.mul_mem (ofNat_mem _ 2) (scalar_mem _ _))
      (v.ring.mul_mem (scalar_mem _ _) (v.ring.add_mem hki₂
        (v.ring.mul_mem (pow_mem hk 2) (v.ring.add_mem v.ring.one_mem (pow_mem hσ 2))))))
      (v.ring.mul_mem (pow_mem hk 2) (v.stable _ hσ))
  have h' := div_scalar_mem hmt 2
  rw [map_ofNat, mul_div_cancel_left₀ _ two_ne] at h'
  exact ⟨hσ,h'⟩

theorem disk (hv : v.o u.k = 0) : DiskData u.d v.ring u.s 2 := by
  obtain ⟨hx, ha, hb⟩ := v.early hv
  obtain ⟨hσ,hτ⟩ := v.state_regular hv hx
  have hn := u.hr.isOpen.mem_nhds u.hs
  refine ⟨v.stable, ⟨u.hr.curvature.contDiffAt hn, u.state.1, OrdGe.of_eq hv⟩,
    ⟨inv_mem u.state.1, v.inv_mem hv.le⟩, ⟨u.hr.tilt.contDiffAt hn, hσ⟩,
    ⟨u.hr.torsion.contDiffAt hn, hτ⟩, (u.hr.positive _ u.hs).ne', u.hr.transverse, ?_⟩
  intro j m hj hj4 hm
  obtain ⟨hma, hmb⟩ := smooth_pair u.hr u.hs hj4 hm
  obtain ⟨ma, mb⟩ := u.modes hj4 hm
  rcases (show (j = 1 ∧ m = 1) ∨ (j = 2 ∧ m = 2) by
    unfold TransportPairs.slot at hm; omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact pair_of_cosine v.stable u.hr u.hs hj4 hm ⟨hma, ma, ha⟩
  · exact pair_of_sine v.stable u.hr u.hs hj4 hm ⟨hmb, mb, hb⟩

/-- No active algebraic Taylor solution has a finite nonzero curvature
at a pole of the signed phase. Later modes are recovered from the actual
terminal rows with earlier displacements still in the disk. -/
theorem not_unit (hi : HasIncrementsOn u.d u.J) : v.o u.k ≠ 0 := by
  intro hv
  have hd := recover_late u.hr u.hs hi u.rows u.two_le u.le_four (v.disk hv)
  obtain ⟨j, m, hj, hm, ha⟩ := u.active
  obtain ⟨hma, hmb⟩ := hd.modes j m hj (hj.trans u.le_four) hm
  exact v.pole_mode (hj.trans u.le_four) hm ha hma.2.2 hmb.2.2

end QS.ClockCurve.Curve.EndPlace
