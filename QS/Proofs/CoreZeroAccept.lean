module

public import QS.Proofs.CoreZeroNormal
import QS.Proofs.AngularDefectBand
import QS.Proofs.AngularDefectCurrent
import QS.Proofs.PrimitiveRankEstimates
import QS.Proofs.PrimitiveRankZero
import QS.Proofs.PrimitiveRankLabel
import QS.Proofs.AxialStrengthLeaves
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import QS.Proofs.AngularDefect
import QS.Proofs.NonzeroJoinLines
import QS.Proofs.ZeroMomentFields
import QS.Lib.Vector3
import QS.Lib.FrenetCross
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Strict tests on the minimizing part of the support, and on all nearby supports from below. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Filter Topology
open scoped ContDiff

noncomputable section

variable (b : Background)


structure Accept (C ε v : ℝ) (x : E3) : Prop where
  small : ‖fderiv ℝ b.Ψ x‖ < ε * size b.Ψ x
  steep : size b.Ψ x < ε * ‖fderiv ℝ b.Jbar x‖
  slope : b.val true v + b.val false v < 32 * C * ‖fderiv ℝ b.Jbar x‖ * b.width v

variable {b} {t v C N ε : ℝ} {i : Bool} {x : E3}

theorem Layer.accept (d : b.Layer t C) (hn : 1 ≤ N) (ne : C*C ≤ N*ε)
    (p : (b.env t).Chosen N i v) (hx : x ∈ b.slow i v) :
    b.Accept C ε v x := by
  have hv := p.label.1
  have hl : v ≤ t := p.label.2
  have ht := b.solid_inc hl (b.level_solid v hx.1.1)
  obtain ⟨_,up,dn,j⟩ := d.estimates _ ht
  have dx := d.dx_pos ht
  have sz : 0 ≤ size b.Ψ x := by unfold size; positivity
  have cp := d.pos
  have np := zero_lt_one.trans_le hn
  have k : b.little i v ≤ C * ‖fderiv ℝ b.Jbar x‖ := by
    obtain ⟨_,_,hm,he⟩ := d.little_min hv hl i
    rw [← he]
    apply (hm hx).trans
    apply (div_le_iff₀ dx).mpr
    linarith [mul_le_mul_of_nonneg_right dn (norm_nonneg (fderiv ℝ b.Jbar x))]
  have sk : N * size b.Ψ x < b.little i v := by
    obtain ⟨_,_,hm,he⟩ := d.big_max hv hl i
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((hm hx).trans_eq he) np.le) p.steep
  constructor
  · have s : N * b.steepness x < |b.Jbar x| := by
      rw [(d.slow_grad hl hx).2,d.value hv hl hx.1]
      exact p.small
    unfold steepness at s
    rw [← mul_div_assoc] at s
    apply lt_of_mul_lt_mul_left _ np.le
    calc
      _ < |b.Jbar x| * ‖fderiv ℝ b.X x‖ := (div_lt_iff₀ dx).mp s
      _ ≤ C * size b.Ψ x * C := mul_le_mul j up dx.le (mul_nonneg cp.le sz)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right ne sz]
  · apply lt_of_mul_lt_mul_left _ np.le
    have nn := d.large
    have le : C ≤ N * ε := le_trans (by nlinarith : C ≤ C*C) ne
    linarith [sk.trans_le k,mul_le_mul_of_nonneg_right le (norm_nonneg (fderiv ℝ b.Jbar x))]
  · have m := d.width_pos hv hl
    have pe : 0 < b.little i v := p.nonzero
    have a : b.val true v ≤ 8 * b.width v * b.little i v := p.width true
    have c : b.val false v ≤ 8 * b.width v * b.little i v := p.width false
    linarith [mul_pos m pe,mul_le_mul_of_nonneg_left k m.le]

theorem Layer.earlier (d : b.Layer t C) (hn : 1 ≤ N) (ne : C*C ≤ N*ε)
    (p : (b.env t).Chosen N i v) :
    ∀ᶠ q in 𝓝[<] v, ∀ y ∈ b.face i q, b.Accept C ε q y := by
  have hv : v ∈ b.I := p.label.1
  have hl : v ≤ t := p.label.2
  have mem := (b.left_mem hv).mono fun _ h => And.intro h.1 (h.2.le.trans hl)
  apply d.transfer hv hl i nhdsWithin_le_nhds mem
  intro q y x hq hy hx lim
  have hs := d.limiting_slow hv hl hq hy hx lim
  have h := d.accept hn ne p hs
  have ht : Tendsto q atTop (𝓝[b.I ∩ Iic t] v) :=
    tendsto_nhdsWithin_iff.mpr ⟨hq.mono_right nhdsWithin_le_nhds,hq.eventually mem⟩
  have e : v ∈ b.I ∩ Iic t := ⟨hv,hl⟩
  have val := ((d.cont_val true).add (d.cont_val false)) v e
  have w := (d.cont_width v e).tendsto.comp ht
  have j := (cont_normD b.fill.equilibrium.isOpen b.sj hx.1.1.1).tendsto.comp lim
  have dp := (cont_normD b.fill.equilibrium.isOpen b.core.extended.primitive.smooth
    hx.1.1.1).tendsto.comp lim
  have s := (cont_size (b := b) hx.1.1.1).tendsto.comp lim
  filter_upwards [dp.eventually_lt (tendsto_const_nhds.mul s) h.small,
    s.eventually_lt (tendsto_const_nhds.mul j) h.steep,
    (val.tendsto.comp ht).eventually_lt ((tendsto_const_nhds.mul j).mul w) h.slope]
    with n hn hg hs using ⟨hn,hg,hs⟩

end

end QS.CoreZero.Background
