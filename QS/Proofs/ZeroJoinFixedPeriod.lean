module

public import QS.Proofs.ZeroJoinFixedBalance
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Two period conditions by extrema on the compact slice. The test functions
s/M and (s/M)(h/M) need not be bounded as the slab shrinks. We only take
limits of their T derivatives. In the product the transport term is exactly
−i n I′ (U/M)(h/M), even at A = 0. -/

public section

namespace QS.Meridian.Fixed.Scale.Pick

open Filter Topology
open scoped ContDiff

variable {b : Scale .zero} (p : b.Pick)

private theorem period {r : ℝ → E3 → ℂ} {c : ℂ}
    (hr : ∀ ε, ContDiffOn ℝ ∞ (r ε) b.U)
    (ht : ∀ q : b.Pick, p.Matches q →
      Tendsto (fun ε => dir b.f.T (r ε) (q.x ε)) b.filt
        (𝓝 ((b.f.Iprime q.point : ℂ) * freq b.n * c))) :
    c = 0 := by
  let κ := InnerProductSpace.toDual ℝ ℂ (freq b.n * c)
  obtain ⟨q,hq,hm⟩ := p.critical_triple (r := fun ε => κ ∘ r ε)
    (fun ε => κ.contDiff.comp_contDiffOn (hr ε))
  have he : κ ((b.f.Iprime q.point : ℂ) * freq b.n * c) = 0 := by
    refine tendsto_nhds_unique ((κ.continuous.tendsto _).comp (ht q hq))
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [q.loc,hm] with ε hy h
    have hd := h.2
    rw [dir, (κ.hasFDerivAt.comp _ (b.reg.diff (hr ε) hy).hasFDerivAt).fderiv] at hd
    exact hd.symm
  rw [mul_assoc, ← Complex.real_smul, map_smul, smul_eq_mul,
    show κ (freq b.n * c) = inner ℝ (freq b.n * c) (freq b.n * c) from rfl,
    real_inner_self_eq_norm_sq] at he
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp
    ((mul_eq_zero.mp he).resolve_left (b.reg.Iprime_pos q.inside).ne'))
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero Complex.I_ne_zero
    (Int.cast_ne_zero.mpr b.hn))

/-- The first period relation tests the derivative of the unweighted `s`. -/
theorem first_period : p.hv - p.Wv = 2 * (↑(deriv b.f.pair b.c) : ℂ) * p.uv := by
  apply sub_eq_zero.mp
  refine p.period (r := b.m b.s) (b.smooth_m b.data.unknowns.s₀.smooth) ?_
  intro q hq
  refine ((q.T_s q.av_zero q.dv_zero).congr (fun _ _ => rfl) ?_).Tdir b.data.unknowns.s₀.smooth
  rw [← hq.h, ← hq.W, ← hq.u]
  linear_combination -(b.f.Iprime q.point : ℂ) * freq b.n * q.first

theorem Ts_zero : Tendsto (fun ε => dir b.f.T (b.m b.s ε) (p.x ε)) b.filt (𝓝 0) := by
  refine ((p.T_s p.av_zero p.dv_zero).congr (fun _ _ => rfl) ?_).Tdir b.data.unknowns.s₀.smooth
  linear_combination (b.f.Iprime p.point : ℂ) * freq b.n * (p.first_period - p.first)

private theorem transport {z : E3} (hz : z ∈ b.U) (ε : ℝ) :
    dir b.f.T (b.m b.H ε) z =
      b.m (b.f.errH b.H) ε z - (b.f.pitch z : ℂ) * (freq b.n * b.m b.H ε z) := by
  have hs := b.reg.smooth_along b.reg.smooth_T b.data.smooth_H
  have hr := b.reg.smooth_along b.f.smooth_R.contDiffOn b.data.smooth_H
  have hg : Set.EqOn (b.f.errH b.H) (fun z =>
      along b.f.T b.H z + b.f.pitch z * along b.f.R b.H z) b.U :=
    fun _ h => (b.reg.PH b.H h).symm.trans (along_P ..)
  unfold m
  rw [coeff_dir b.reg b.data.smooth_H hz (b.reg.equiv_T hz), coeff_congr b.reg hz hg,
    coeff_add b.reg hz hs (b.reg.smooth_omega.mul hr), coeff_mul (b.reg.inv_pitch hz),
    coeff_R b.reg b.data.smooth_H hz b.hn, add_sub_cancel_right]

private theorem product {z : E3} (hz : z ∈ b.U) (ε : ℝ) :
    dir b.f.T (fun x => b.m b.s ε x * b.m b.H ε x) z =
      dir b.f.T (b.m b.s ε) z * b.m b.H ε z +
      b.m b.s ε z * b.m (b.f.errH b.H) ε z -
      (b.f.Iprime z : ℂ) * freq b.n * (b.m b.W ε z * b.m b.H ε z) := by
  have hs := b.reg.diff (b.smooth_m (g := b.s) b.data.unknowns.s₀.smooth ε) hz
  have hh := b.reg.diff (b.smooth_m b.data.smooth_H ε) hz
  have hder : dir b.f.T (fun x => b.m b.s ε x * b.m b.H ε x) z =
      dir b.f.T (b.m b.s ε) z * b.m b.H ε z + b.m b.s ε z * dir b.f.T (b.m b.H ε) z := by
    simp only [dir, fderiv_fun_mul hs hh, add_apply, smul_apply, smul_eq_mul]
    ring
  have hw : b.m b.W ε z = (b.f.A z : ℂ) * b.m b.s ε z := coeff_mul (b.pair.eq z hz)
  rw [hder, transport hz, hw, b.f.pitch_eq, Complex.ofReal_mul]
  ring

/-- Return condition, with no division by A, also when the pitch is flat. -/
theorem second_period : p.Wv * p.hv = 0 := by
  apply neg_eq_zero.mp
  refine p.period (r := fun ε x => b.m b.s ε x * b.m b.H ε x)
    (fun ε => (b.smooth_m b.data.unknowns.s₀.smooth ε).mul (b.smooth_m b.data.smooth_H ε)) ?_
  intro q hq
  have hi := ((Complex.continuous_ofReal.tendsto _).comp
    (q.eval b.reg.smooth_Iprime.continuousOn)).mul (tendsto_const_nhds (x := freq b.n))
  have he := q.error_product b.data.unknowns.s₀ b.data.forcing.PH
  have hh : Tendsto (fun ε => b.m b.H ε (q.x ε)) b.filt (𝓝 q.hv) := q.h.lim
  have hw : Tendsto (fun ε => b.m b.W ε (q.x ε)) b.filt (𝓝 q.Wv) := q.weighted.lim
  have ht := ((q.Ts_zero.mul hh).add he).sub (hi.mul (hw.mul hh))
  rw [zero_mul, add_zero, zero_sub, ← mul_neg, hq.W, hq.h] at ht
  exact ht.congr' (q.loc.mono fun ε h => (product h ε).symm)

end QS.Meridian.Fixed.Scale.Pick
