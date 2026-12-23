module

public import QS.Proofs.IsoFixedTouch
import Mathlib.Analysis.Complex.Basic

/-! The period argument. At a critical point of the imaginary part of (A s / b²)ₙ times the
conjugate mode of h the phases cancel. The error on P h is multiplied by a mode of order one,
so even this product vanishes on the squared normalization scale. -/

@[expose] public section

namespace QS.Meridian.Fixed.Scale.Pick

open Filter Topology
open High (terms)
open scoped ContDiff ComplexConjugate

variable {b : Scale .nonzero} (p : b.Pick)

noncomputable def defect (b : Scale .nonzero) : Marker b ℂ where
  value := b.product b.H b.H
  lim := fun q => q.hv * conj q.hv
  smooth := b.product_smooth b.data.smooth_H b.data.smooth_H
  tends := fun q => q.h.square
  still := fun q => q.h.stationary q.PH

private theorem product_error : Tendsto (fun ε =>
    b.m b.ws ε (p.x ε) * conj (b.m (along b.f.P b.H) ε (p.x ε))) b.filt (𝓝 0) := by
  have ht := p.error_product b.ws_control b.data.forcing.PH
  rw [tendsto_zero_iff_norm_tendsto_zero] at ht ⊢
  refine ht.congr' ?_
  filter_upwards [p.loc] with ε hx
  have he : b.m (along b.f.P b.H) ε (p.x ε) = b.m (b.f.errH b.H) ε (p.x ε) :=
    coeff_congr b.reg hx (fun _ hz => b.reg.PH _ hz)
  rw [he, norm_mul, norm_mul, RCLike.norm_conj]

noncomputable def rate :=
  b.weight p.point * b.f.A p.point *
    ((terms b.f).B p.point * (b.n : ℝ)) * (terms b.f).δ p.point

theorem rate_ne : p.rate ≠ 0 := by
  have hb : (terms b.f).B p.point ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ (b.reg.rho_pos p.inside).ne'))
  have hd : (terms b.f).δ p.point ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr (b.reg.ell_pos p.inside).ne') (b.reg.rho_pos p.inside).ne'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (weight_ne p.inside) p.pairing_ne)
    (mul_ne_zero hb (Int.cast_ne_zero.mpr b.hn))) hd

private theorem imag_limit :
    Tendsto (fun ε => (dir b.f.T (b.product b.ws b.H ε) (p.x ε)).im)
      b.filt (𝓝 (p.rate * ‖p.hv‖ ^ 2)) := by
  have ht := ((p.Pws p.u_zero).lim.mul ((Complex.conjCLE.continuous.tendsto _).comp
    p.h.lim)).add p.product_error
  rw [add_zero, Complex.conjCLE_apply] at ht
  have he := (Complex.continuous_im.tendsto _).comp ht
  simp only [Function.comp_def] at he
  rw [show (↑(b.weight p.point) * (↑(b.f.A p.point) *
      ((↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
        ↑((terms b.f).δ p.point) * p.hv))) * conj p.hv =
      ↑(b.weight p.point) * ↑(b.f.A p.point) *
      (↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
      ↑((terms b.f).δ p.point) * (p.hv * conj p.hv) by ring, Complex.mul_conj'] at he
  have hi : (↑(b.weight p.point) * ↑(b.f.A p.point) *
      (↑((terms b.f).B p.point) * freq b.n + ↑((terms b.f).py p.point)) *
      ↑((terms b.f).δ p.point) * (‖p.hv‖ : ℂ) ^ 2 : ℂ).im = p.rate * ‖p.hv‖ ^ 2 := by
    simp [rate, freq, sq]
  rw [hi] at he
  refine he.congr' ?_
  exact p.loc.mono fun ε hx => congrArg Complex.im (product_T hx b.ws_control.smooth p.h.smooth ε).symm

theorem h_zero : p.hv = 0 := by
  let r := b.product b.ws b.H
  have hs : ∀ ε, ContDiffOn ℝ ∞ (r ε) b.U :=
    b.product_smooth b.ws_control.smooth b.data.smooth_H
  obtain ⟨q, -, he, hm⟩ := p.critical (defect b) (r := fun ε => Complex.imCLM ∘ r ε)
    (fun ε => Complex.imCLM.contDiff.comp_contDiffOn (hs ε))
  have hz : q.rate * ‖q.hv‖ ^ 2 = 0 := by
    apply tendsto_nhds_unique q.imag_limit
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [q.loc, hm] with ε hx hh
    have := hh.2
    rw [dir, (Complex.imCLM.hasFDerivAt.comp _ (b.reg.diff (hs ε) hx).hasFDerivAt).fderiv] at this
    exact this.symm
  have hq := norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left q.rate_ne))
  change q.hv * conj q.hv = p.hv * conj p.hv at he
  rw [hq, zero_mul] at he
  by_contra hn
  exact mul_ne_zero hn (show conj p.hv ≠ 0 by simpa using hn) he.symm

/-- All six components vanish along every moving point. -/
theorem state_zero_nonzero :
    Tendsto (fun ε => b.state (b.M ε) (p.x ε)) b.filt (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have he : p.val (b.y i) = 0 := by
    fin_cases i
    · exact p.y_zero
    · exact p.d_zero
    · exact p.u_zero
    · exact p.e_zero
    · exact p.h_zero
    · exact p.pe_zero
  have ht := p.lim_field i
  rw [he] at ht
  exact ht

end QS.Meridian.Fixed.Scale.Pick
