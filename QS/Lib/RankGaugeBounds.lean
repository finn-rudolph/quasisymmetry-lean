module

public import QS.Lib.RankGaugeForce
public import QS.Lib.RankGaugeAxis
import QS.Proofs.PrimitiveRankProjection
import QS.Proofs.PrimitiveRankHessian
import QS.Proofs.CoreActionSlice
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Bounds on a compact period of the actual chart. The inverse derivative compares
the spatial norm of dΨ with the two partials of H, without a radial lower bound. -/

@[expose] public section

namespace QS.RankDisk.Gauge.Shift

open Set Filter Topology PrimitiveRank RankOne Metric
open scoped ContDiff

noncomputable section

variable {i : Input} {R : Product i} {D : Plan R} {C : Shift D} {r : ℝ} {u : Cover}

theorem relative_all (R : Product i) (m n : ℕ) :
    ∃ W : Set E3, IsOpen W ∧ i.Γ ⊆ W ∧ ∃ M : ℝ, 0 < M ∧ ∀ j ≤ m, ∀ x ∈ W,
      ‖iteratedFDeriv ℝ j i.potential x‖ ≤ M * ‖fderiv ℝ i.Ψ x‖ ^ n := by
  have each (j : ℕ) : ∃ W : Set E3, IsOpen W ∧ i.Γ ⊆ W ∧ ∃ M : ℝ, 0 < M ∧ ∀ x ∈ W,
      ‖iteratedFDeriv ℝ j i.potential x‖ ≤ M * ‖fderiv ℝ i.Ψ x‖ ^ n := by
    obtain ⟨W,ho,hm,_,M,hM,h⟩ := R.relative j n
    rw [i.core.orbit _ R.core] at hm
    exact ⟨W,ho,hm,M,hM,fun _ hx => (le_add_of_nonneg_left (norm_nonneg _)).trans (h _ hx)⟩
  induction m with
  | zero =>
    obtain ⟨W,ho,hm,M,hM,h⟩ := each 0
    exact ⟨W,ho,hm,M,hM,fun j hj => by rw [Nat.eq_zero_of_le_zero hj]; exact h⟩
  | succ m ih =>
    obtain ⟨W,ho,hm,M,hM,h⟩ := ih
    obtain ⟨V,hv,hn,N,hN,g⟩ := each (m+1)
    refine ⟨W ∩ V,ho.inter hv,subset_inter hm hn,max M N,lt_max_of_lt_left hM,?_⟩
    intro j hj x hx
    rcases hj.eq_or_lt with he|he
    · rw [he]
      exact (g _ hx.2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    · exact (h _ (Nat.le_of_lt_succ he) _ hx.1).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

def gradSize (H : Plane → ℝ) (z : Plane) := |part X H z| + |part Y H z|

theorem grad_nonneg (H : Plane → ℝ) (z : Plane) : 0 ≤ gradSize H z :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem partial_bound (H : Plane → ℝ) (z : Plane) (w : Cover) :
    ‖fderiv ℝ H z w.2‖ ≤ gradSize H z * ‖w‖ := by
  have hm : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  have ha : |w.2.1| ≤ ‖w‖ := (norm_fst_le w.2).trans hm
  have hb : |w.2.2| ≤ ‖w‖ := (norm_snd_le w.2).trans hm
  rw [dir,Real.norm_eq_abs,gradSize,add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
  · rw [abs_mul,mul_comm]; exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

namespace Local

variable (h : C.Local r)
include h

theorem smooth_point : ContDiffOn ℝ ∞ C.point (C.disk r).domain :=
  fun u hu => (Valid.point_smooth (u := u) (h.valid _ hu.2)).contDiffWithinAt

theorem maps_point : MapsTo C.point (C.disk r).domain i.U :=
  fun u hu => Valid.inU (u := u) (h.valid _ hu.2)

theorem inv_cont : ContinuousOn (fun u => (fderiv ℝ C.point u).inverse) (C.disk r).domain := by
  intro u hu
  have hv := h.valid _ hu.2
  have hinv := isInvertible_of_bijective (Valid.point_bij (u := u) hv)
  exact ((hinv.contDiffAt_map_inverse (n := ∞)).continuousAt.comp
    ((Valid.point_smooth (u := u) hv).continuousAt_fderiv (by simp))).continuousWithinAt

theorem spatial_deriv (hu : u ∈ (C.disk r).domain) (v : Cover) :
    fderiv ℝ i.Ψ (C.point u) (fderiv ℝ C.point u v) =
      (i.ε * (i.A₀ / D.d)) * fderiv ℝ D.H u.2 v.2 := by
  have hv := h.valid _ hu.2
  have hq := (Valid.point_smooth (u := u) hv).differentiableAt (by simp)
  have hp := primitive_differentiableAt i.fill i.core (h.maps_point hu)
  have he : i.Ψ ∘ C.point =ᶠ[𝓝 u] fun y => (i.ε*(i.A₀/D.d))*D.H y.2 + i.Ψ₀ := by
    filter_upwards [(open_domain _).mem_nhds hu] with y hy
    have hh := Valid.label (u := y) (h.valid _ hy.2)
    unfold Input.signed at hh
    rw [Function.comp_apply,mul_assoc,← hh,← mul_assoc,i.e2,one_mul,sub_add_cancel]
  have h1 := he.fderiv_eq (𝕜 := ℝ)
  have h2 := ((((hv.hH.differentiableAt (by simp)).hasFDerivAt.comp u
    (hasFDerivAt_snd (𝕜 := ℝ) (p := u))).const_mul (i.ε*(i.A₀/D.d))).add_const i.Ψ₀).fderiv
  simp only [Function.comp_def] at h2
  rw [fderiv_comp u hp hq,h2] at h1
  exact DFunLike.congr_fun h1 v

theorem spatial_norm (hu : u ∈ (C.disk r).domain) {N : ℝ} (hn : 0 < N)
    (hN : ‖(fderiv ℝ C.point u).inverse‖ ≤ N) :
    ‖fderiv ℝ i.Ψ (C.point u)‖ ≤ (‖i.ε*(i.A₀/D.d)‖ * N) * gradSize D.H u.2 := by
  have hinv := isInvertible_of_bijective (Valid.point_bij (u := u) (h.valid _ hu.2))
  let L := (fderiv ℝ C.point u).inverse
  have h0 := grad_nonneg D.H u.2
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
  intro w
  have hw := h.spatial_deriv hu (L w)
  rw [show fderiv ℝ C.point u (L w) = w from hinv.self_apply_inverse _] at hw
  rw [hw,norm_mul]
  have hl : ‖L w‖ ≤ N*‖w‖ :=
    (L.le_opNorm w).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _))
  calc
    _ ≤ ‖i.ε*(i.A₀/D.d)‖ * (gradSize D.H u.2 * (N*‖w‖)) :=
      mul_le_mul_of_nonneg_left ((partial_bound _ _ _).trans
        (mul_le_mul_of_nonneg_left hl h0)) (norm_nonneg _)
    _ = _ := by ring

theorem compact_bounds {K : Set Cover} (hk : IsCompact K) (hsub : K ⊆ (C.disk r).domain) (m : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ u ∈ K, ‖(fderiv ℝ C.point u).inverse‖ ≤ N ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j C.point u‖ ≤ N^j := by
  have hs := open_domain (C.disk r)
  have hc (j : ℕ) : ContinuousOn (fun u => ‖iteratedFDeriv ℝ j C.point u‖) K := by
    have h1 := h.smooth_point.continuousOn_iteratedFDerivWithin (m := j) (by simp)
      hs.uniqueDiffOn
    exact ((h1.congr (iteratedFDerivWithin_of_isOpen j hs).symm).mono hsub).norm
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn
    (continuousOn_finsetSum (Finset.range (m+1)) fun j _ => hc j)
  obtain ⟨P,hP⟩ := hk.exists_bound_of_continuousOn (h.inv_cont.mono hsub)
  let N := max 1 (max M P)
  have hn : 1 ≤ N := le_max_left _ _
  refine ⟨N,zero_lt_one.trans_le hn,fun u hu =>
    ⟨(hP u hu).trans ((le_max_right M _).trans (le_max_right _ _)),?_⟩⟩
  intro j h1 hj
  have hb := hM u hu
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hb
  have hn' : N ≤ N^j := by simpa using pow_le_pow_right₀ hn h1
  exact (Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k C.point u‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (hb.trans (((le_max_left M P).trans (le_max_right 1 _)).trans hn'))

theorem composition_bound (hu : u ∈ (C.disk r).domain) {m : ℕ} {M N : ℝ}
    (hM : ∀ j ≤ m, ‖iteratedFDeriv ℝ j i.potential (C.point u)‖ ≤ M)
    (hN : ∀ j : ℕ, 1 ≤ j → j ≤ m → ‖iteratedFDeriv ℝ j C.point u‖ ≤ N^j) :
    ‖iteratedFDeriv ℝ m C.rho u‖ ≤ ‖i.ε*i.A₀/i.b‖ * (m.factorial * M * N^m) := by
  have hs := open_domain (C.disk r)
  have hU := i.eqm.isOpen
  have h1 : ContDiffOn ℝ ∞ i.potential i.U := i.ang.potential_smooth
  have h2 := h1.comp h.smooth_point h.maps_point
  have he := norm_iteratedFDerivWithin_comp_le h1 h.smooth_point (n := m) (by simp)
    hU.uniqueDiffOn hs.uniqueDiffOn h.maps_point hu (C := M) (D := N)
    (by intro j hj; rw [iteratedFDerivWithin_of_isOpen j hU (h.maps_point hu)]; exact hM j hj)
    (by intro j h1 h2; rw [iteratedFDerivWithin_of_isOpen j hs hu]; exact hN j h1 h2)
  rw [iteratedFDerivWithin_of_isOpen m hs hu] at he
  change ‖iteratedFDeriv ℝ m ((i.ε*i.A₀/i.b) • (i.potential ∘ C.point)) u‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply ((h2.contDiffAt (hs.mem_nhds hu)).of_le (by simp)),norm_smul]
  exact mul_le_mul_of_nonneg_left he (norm_nonneg _)

end Local
end
end QS.RankDisk.Gauge.Shift
