module

public import QS.Lib.RankGaugeBounds
import QS.Proofs.CoreActionSlice
import QS.Proofs.PrimitiveRankProjection
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! A full period in the shifted longitude, and uniform bounds for all its translates. -/

public section

namespace QS.RankDisk.Gauge.Shift.Local

open Set Filter Topology PrimitiveRank RankOne Metric
open scoped ContDiff

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ}
  {z : Plane} (h : C.Local r)

include h

theorem periodic_add (hz : z ∈ (C.disk r).base) (l : ℝ) (k : ℤ) :
    C.rho (l + k*(C.disk r).period,z) = C.rho (l,z) := by
  have he := (h.fibers (u := (l + k*(C.disk r).period,z)) (v := (l,z))
    ⟨trivial,hz⟩ ⟨trivial,hz⟩).2 ⟨rfl,k,by rw [add_sub_cancel_left]; rfl⟩
  have hp := congrArg (original D.units i.ε) he
  rw [original_point,original_point] at hp
  unfold rho
  rw [hp]

theorem periodic (hz : z ∈ (C.disk r).base) :
    Function.Periodic (fun l => C.rho (l,z)) (C.disk r).period := by
  intro l
  simpa using h.periodic_add hz l 1

theorem mean (hz : z ∈ (C.disk r).base) :
    (∫ l in (0:ℝ)..(C.disk r).period, C.rho (l,z)) = 0 := by
  have hv := h.valid _ hz
  have hm := i.ang.potential_mean _ (Valid.inU (u := (0,z)) hv)
  unfold actionMean at hm
  have hp : 2 * Real.pi ≠ 0 := by positivity
  have h0 := (div_eq_zero_iff.mp hm).resolve_right hp
  have he (v : ℝ) : C.rho (D.g*v,z) =
      i.ε * i.A₀ / i.b * i.potential (i.Φ v (C.point (0,z))) := by
    have hh := Valid.action (u := (0,z)) hv v
    simp only [zero_add] at hh
    rw [rho,hh]
  have ht := intervalIntegral.smul_integral_comp_mul_left (fun l => C.rho (l,z))
    (a := 0) (b := 2*Real.pi) D.g
  rw [mul_zero,mul_comm D.g (2*Real.pi)] at ht
  change (∫ l in (0:ℝ)..(2*Real.pi*D.g), C.rho (l,z)) = 0
  rw [← ht]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, Input.potential,h0,mul_zero,smul_zero]

theorem reduce (hz : z ∈ (C.disk r).base) (l : ℝ) (m : ℕ) :
    ∃ τ ∈ Icc 0 (C.disk r).period,
      iteratedFDeriv ℝ m C.rho (τ,z) = iteratedFDeriv ℝ m C.rho (l,z) := by
  obtain ⟨k,t,ht,he⟩ := CoreAction.exists_reduce 0 (l / D.g)
  let τ := t*D.g
  let v : Cover := (k*(C.disk r).period,0)
  have hv : τ + k*(C.disk r).period = l := by
    change t*D.g + k*(2*Real.pi*D.g) = l
    rw [← mul_assoc (k:ℝ),← add_mul,← he,div_mul_cancel₀ _ D.gp.ne']
  refine ⟨τ,⟨mul_nonneg ht.1 D.gp.le,mul_le_mul_of_nonneg_right
    (show t ≤ 2 * Real.pi by linarith [ht.2]) D.gp.le⟩,?_⟩
  have hh : (fun w => C.rho (w + v)) =ᶠ[𝓝 ((τ,z):Cover)] C.rho := by
    filter_upwards [(open_domain (C.disk r)).mem_nhds
      (show ((τ,z):Cover) ∈ (C.disk r).domain from ⟨trivial,hz⟩)] with w hw
    have heq : w + v = (w.1 + k*(C.disk r).period,w.2) := by ext <;> simp [v]
    rw [heq,h.periodic_add hw.2]
  have htv : ((τ,z):Cover)+v = (l,z) := by simp [v,hv]
  rw [← (hh.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_comp_add_right,htv]

theorem block {W : Set E3} (ho : IsOpen W) (hg : i.Γ ⊆ W) :
    ∃ (K : Set Cover) (s : ℝ), IsCompact K ∧ K ⊆ (C.disk r).domain ∧ MapsTo C.point K W ∧
      0 < s ∧ s ≤ r ∧ ∀ z : Plane, z.1^2+z.2^2 < s^2 →
        z ∈ (C.disk r).base ∧ ∀ t ∈ Icc 0 (C.disk r).period, ((t,z):Cover) ∈ K := by
  let V := (C.disk r).domain ∩ C.point ⁻¹' W
  have hv : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    have hc := (Valid.point_smooth (u := u) (h.valid _ hu.1.2)).continuousAt
    exact inter_mem ((open_domain _).mem_nhds hu.1) (hc.preimage_mem_nhds (ho.mem_nhds hu.2))
  have haxis : Icc 0 (C.disk r).period ×ˢ ({0} : Set Plane) ⊆ V := by
    rintro ⟨l,z⟩ ⟨_,hz⟩
    obtain rfl : z = 0 := hz
    exact ⟨⟨trivial,h.zero⟩, hg (C.axis_mem l)⟩
  obtain ⟨A,B,_,hB,hA,h0,hh⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton hv haxis
  obtain ⟨s,hs,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (hB.mem_nhds (h0 (mem_singleton _)))
  let K := Icc 0 (C.disk r).period ×ˢ closedBall (0 : Plane) s
  have hK : K ⊆ V := fun _ hu => hh ⟨hA hu.1,hsub hu.2⟩
  have hn := (open_base _).mem_nhds h.zero
  obtain ⟨a,ha,hz⟩ := small_radius (eventually_mem_set.mpr (inter_mem hn (closedBall_mem_nhds _ hs)))
  refine ⟨K,min a r,isCompact_Icc.prod (isCompact_closedBall _ _),fun _ hu => (hK hu).1,
    fun _ hu => (hK hu).2,lt_min ha h.pos,min_le_right _ _,?_⟩
  intro z hzz
  have hm := hz z (hzz.trans_le (pow_le_pow_left₀ (le_min ha.le h.pos.le) (min_le_left _ _) _))
  exact ⟨hm.1,fun _ ht => ⟨ht,hm.2⟩⟩

theorem bounds : (C.disk r).RelativeBounds := by
  intro m n
  obtain ⟨W,ho,hg,M,hM,hw⟩ := relative_all R m n
  obtain ⟨K,s,hk,hsub,hW,hs,hsmall,hz⟩ := h.block ho hg
  obtain ⟨N,hN,hh⟩ := h.compact_bounds hk hsub m
  let L := ‖i.ε*(i.A₀/D.d)‖ * N
  have hL : 0 < L := mul_pos (norm_pos_iff.mpr (mul_ne_zero i.ep
    (div_ne_zero i.ap.ne' D.pos.ne'))) hN
  have he : 0 < ‖i.ε*i.A₀/i.b‖ := norm_pos_iff.mpr
    (div_ne_zero (mul_ne_zero i.ep i.ap.ne') i.bp.ne')
  let P := ‖i.ε*i.A₀/i.b‖ * (m.factorial * (M * L^n) * N^m)
  refine ⟨s,P,hs,hsmall,by unfold P; positivity,?_⟩
  intro l z hzz
  obtain ⟨h1,h2⟩ := hz z hzz
  obtain ⟨τ,ht,htl⟩ := h.reduce h1 l m
  let u : Cover := (τ,z)
  have hu : u ∈ K := h2 τ ht
  have hh' := hh u hu
  have hb : ‖fderiv ℝ i.Ψ (C.point u)‖ ≤ L * gradSize D.H z :=
    h.spatial_norm (hsub hu) hN hh'.1
  have hb' (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j i.potential (C.point u)‖ ≤ M * (L * gradSize D.H z)^n :=
    (hw j hj _ (hW hu)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb _) hM.le)
  change ‖iteratedFDeriv ℝ m C.rho (l,z)‖ ≤ P * gradSize D.H z ^ n
  rw [← htl]
  refine (h.composition_bound (hsub hu) hb' hh'.2).trans_eq ?_
  unfold P
  ring

end QS.RankDisk.Gauge.Shift.Local
