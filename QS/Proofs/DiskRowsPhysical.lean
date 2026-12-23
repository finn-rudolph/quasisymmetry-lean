module

public import QS.Proofs.DiskRowsFrame
public import QS.Proofs.DiskRowsTransport
public import QS.Proofs.DiskRowsParticular
public import QS.Proofs.DiskRowsInduction
public import QS.Proofs.DiskRowsRiccati
import Mathlib.Tactic.Ring

/-! Recover the Cartesian equations from the actual disk and identify the shape. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {U : Set E3} {B : E3 → E3} {p : E3 → ℝ} {d : BoozerDisk} {c : TransportPairs}

theorem fit_radial (hd : IsBoozerDisk U B p d) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : Fit d 4 (radial (d.rowData c)) d.β := by
  refine ((fit_particular hd hf hs).add (fit_transport hd hs)).congr ?_
  intro x _
  simp [BoozerDisk.H]

theorem fit_velocity_component (hd : IsBoozerDisk U B p d) {e : ℝ → E3}
    {P Q : Poly} (hl : Fit d 5 Q (proj e d.Xl)) (hu : Fit d 5 (du P) (proj e d.Xu))
    (hv : Fit d 5 (dv P) (proj e d.Xv)) :
    Fit d 5 (Q + speed d.profiles * R P) (proj e d.W) := by
  refine (hl.add ((fit_speed hd).mul ((hv.u_mul.sub hu.v_mul).of_le (by decide)))).congr ?_
  intro x _
  simp only [BoozerDisk.W,proj,profile,inner_add_left,inner_sub_left,real_inner_smul_left]

theorem fit_W (hd : IsBoozerDisk U B p d) (c : TransportPairs) :
    Fit3 d 5 (W (d.rowData c) (actual d)) d.W :=
  ⟨fit_velocity_component hd (P := (actual d).N) (fit_Xl hd c).N (fit_Xu hd).N (fit_Xv hd).N,
   fit_velocity_component hd (P := (actual d).L) (fit_Xl hd c).L (fit_Xu hd).L (fit_Xv hd).L,
   fit_velocity_component hd (P := (actual d).T) (fit_Xl hd c).T (fit_Xu hd).T (fit_Xv hd).T⟩

theorem fit_dot (hd : IsBoozerDisk U B p d) {A C : Triple} {a b : VectorMap}
    (ha : Fit3 d 5 A a) (hb : Fit3 d 5 C b) : Fit d 5 (dot A C) (fun x => inner ℝ (a x) (b x)) := by
  refine (((ha.N.mul hb.N).add (ha.L.mul hb.L)).add (ha.T.mul hb.T)).congr ?_
  intro x _
  have hs := Frame.frame_sum hd.smooth_axis hd.unit_speed hd.curvature_pos x.1 (b x)
  symm
  calc inner ℝ (a x) (b x) = inner ℝ (a x)
        (inner ℝ (b x) (deriv d.axis x.1) • deriv d.axis x.1 +
         inner ℝ (b x) (Frenet.normal d.axis x.1) • Frenet.normal d.axis x.1 +
         inner ℝ (b x) (Frenet.binormal d.axis x.1) • Frenet.binormal d.axis x.1) := by rw [← hs]
    _ = _ := by simp only [proj,inner_add_right,inner_smul_right]; ring

theorem fit_det (hd : IsBoozerDisk U B p d) (c : TransportPairs) :
    Fit d 5 (det (Xu (actual d)) (Xv (actual d)) (Xl (d.rowData c) (actual d))) d.S := by
  have a := fit_Xu hd
  have b := fit_Xv hd
  have t := fit_Xl hd c
  have h1 := ((a.L.mul b.T).sub (a.T.mul b.L)).mul t.N
  have h2 := ((a.T.mul b.N).sub (a.N.mul b.T)).mul t.L
  have h3 := ((a.N.mul b.L).sub (a.L.mul b.N)).mul t.T
  refine ((h1.add h2).add h3).congr ?_
  intro x _
  have h := detR_inner (d.Xu x) (d.Xv x) (d.Xl x) (Frenet.normal d.axis x.1)
    (Frenet.binormal d.axis x.1) (deriv d.axis x.1)
  rw [inner_cross_eq,inner_cross_eq,
    Frame.cross_binormal_tangent hd.smooth_axis hd.unit_speed hd.curvature_pos,
    real_inner_self_eq_norm_sq,Frame.norm_normal hd.curvature_pos,one_pow,mul_one] at h
  exact h

theorem W_eq (hd : IsBoozerDisk U B p d) {x : ℝ × ℝ × ℝ} (hx : x ∈ d.domain) :
    d.W x = d.S x • B (d.X x) := by
  rw [hd.contravariant _ hx,smul_smul,mul_inv_cancel₀ (hd.positive _ hx).ne',one_smul]

theorem equations (hd : IsBoozerDisk U B p d) (hS : Fit d 5 (density d.profiles) d.S)
    (hG : Fit d 6 (longitudinal d.profiles) (profile d.G))
    (hβ : Fit d 4 (radial (d.rowData c)) d.β) :
    Equations (d.rowData c) (actual d) := by
  have hw := fit_W hd c
  have hj := fit_angular hd
  constructor
  · refine fit_agree (fit_dot hd hw (fit_Xu hd)) (hS.mul (hβ.u_mul.sub hj.v_mul)) ?_
    intro x hx
    rw [W_eq hd hx,real_inner_smul_left,hd.covariant_u x hx]
    rfl
  · refine fit_agree (fit_dot hd hw (fit_Xv hd)) (hS.mul (hβ.v_mul.add hj.u_mul)) ?_
    intro x hx
    rw [W_eq hd hx,real_inner_smul_left,hd.covariant_v x hx]
    rfl
  · refine fit_agree (fit_dot hd hw (fit_Xl hd c)) (hS.mul (hG.of_le (by decide))) ?_
    intro x hx
    rw [W_eq hd hx,real_inner_smul_left,hd.longitudinal x hx]
    rfl
  · exact ((fit_det hd c).eq hS).of_le (by decide)

theorem physical (hd : IsBoozerDisk U B p d) (hg : d.InGauge) (hf : d.HasRadialForce)
    (hs : d.HasRadialSplit c) : d.HasPressureRows c := by
  have hS := fit_density hd hf hs
  have hG := fit_long_of hd (fit_combined hd hf hs)
  have hβ := fit_radial hd hf hs
  have eqs := equations hd hS hG hβ
  have lin := leading_forced eqs hd.curvature_pos (actual_center d) (actual_tilt hd c)
  have reg := regular hd hs
  have hr := riccati eqs reg lin
  have close := shape_matches eqs hd.curvature_pos hd.n_ne_zero lin (by decide : 1 ≤ 5) (by decide)
  exact ⟨reg,compatible hd hg hs,curvature_periodic hd.closed_axis.periodic,
    torsion_periodic hd.closed_axis.periodic,tilt_period hd,rates reg hr,
    ⟨hS.toMatches,hG.toMatches,hβ.toMatches,
      matches_of_highOrder (by decide : 5 ≤ 6) close.N,
      matches_of_highOrder (by decide : 5 ≤ 6) close.L,
      matches_of_highOrder (by decide : 5 ≤ 6) close.T⟩,
    rows eqs hd.curvature_pos hd.n_ne_zero lin hr⟩

end

end QS.DiskRows
