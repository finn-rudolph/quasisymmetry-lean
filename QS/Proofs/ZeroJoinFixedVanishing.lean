module

public import QS.Proofs.ZeroJoinFixedPeriod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! At a critical point of x ↦ ⟨x,T(x)⟩ the curvature is nonzero.
The imaginary part of the remaining coefficient rules out a nonzero
limiting azimuthal displacement. -/

public section

namespace QS.Meridian.Fixed.Scale.Pick

open Filter Topology
open scoped ContDiff

variable {b : Scale .zero} (p : b.Pick)

theorem curved : ∃ q : b.Pick, p.Matches q ∧ b.f.k q.point ≠ 0 := by
  let g := fun z => inner ℝ z (b.f.T z)
  have hs : ContDiffOn ℝ ∞ g b.U := contDiffOn_id.inner ℝ b.reg.smooth_T
  obtain ⟨q,hq,hm⟩ := p.critical_triple (r := fun _ => g) (fun _ => hs)
  refine ⟨q,hq,?_⟩
  have he : along b.f.T g q.point = 0 :=
    tendsto_nhds_unique (q.eval (b.reg.smooth_along b.reg.smooth_T hs).continuousOn)
      (tendsto_const_nhds.congr' (hm.mono fun _ h => h.2.symm))
  intro hzero
  unfold along g at he
  have hd := fderiv_inner_apply ℝ (differentiableAt_id (x := q.point) (𝕜 := ℝ))
    (b.reg.diff b.reg.smooth_T q.inside) (b.f.T q.point)
  simp only [id_eq] at hd
  rw [hd, b.reg.dT_T q.inside, hzero, zero_smul, inner_zero_right, zero_add, fderiv_id,
    ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, b.reg.norm_T q.inside] at he
  norm_num at he

private theorem algebra {k L a : ℝ} {n : ℤ} {u h w : ℂ} (hk : k ≠ 0) (hn : n ≠ 0)
    (hc : (k : ℂ) * freq n * u + (L : ℂ) * (h+w) = 0)
    (hp : h - w = (a : ℂ) * u) (hr : w*h = 0) : u = 0 ∧ h = 0 ∧ w = 0 := by
  have hu : u = 0 := by
    obtain ⟨r,he⟩ : ∃ r : ℝ, h+w = (r : ℂ) * u := by
      rcases mul_eq_zero.mp hr with hw | hh
      · exact ⟨a, by simpa [hw] using hp⟩
      · exact ⟨-a, by rw [Complex.ofReal_neg]; linear_combination 2 * hh - hp⟩
    rw [he, ← mul_assoc, ← add_mul] at hc
    refine (mul_eq_zero.mp hc).resolve_left ?_
    intro heq
    have hi := congrArg Complex.im heq
    simp [freq] at hi
    exact (hi.elim hk hn)
  rw [hu,mul_zero,sub_eq_zero] at hp
  rw [hp] at hr
  have hw := (mul_eq_zero.mp hr).elim id id
  exact ⟨hu, hp.trans hw, hw⟩

theorem zeros : p.uv = 0 ∧ p.hv = 0 ∧ p.Wv = 0 := by
  obtain ⟨q,hq,hk⟩ := p.curved
  refine algebra (L := b.f.ρ q.point * b.f.g q.point)
    (a := 2 * deriv b.f.pair b.c) hk b.hn ?_ ?_ p.second_period
  · rw [Complex.ofReal_mul, ← hq.u, ← hq.h, ← hq.W]
    exact q.curvature_row
  · rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact p.first_period

theorem wv_zero : p.wv = 0 := by
  have he := p.first
  rw [p.zeros.2.1,p.zeros.2.2,add_zero,add_zero] at he
  exact (mul_eq_zero.mp he).resolve_left (Complex.ofReal_ne_zero.mpr (b.reg.b_pos p.inside).ne')

/-- Uniformly over all choices of moving point, the normalized state tends to zero. -/
theorem state_zero :
    Tendsto (fun ε => b.state (b.M ε) (p.x ε)) b.filt (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he : p.val (b.y i) = 0 := by
    fin_cases i
    · exact p.av_zero
    · exact p.dv_zero
    · exact p.zeros.1
    · exact p.wv_zero
    · exact p.zeros.2.1
    · exact p.zeros.2.2
  have ht := p.lim_field i
  rw [he] at ht
  exact ht

end QS.Meridian.Fixed.Scale.Pick
