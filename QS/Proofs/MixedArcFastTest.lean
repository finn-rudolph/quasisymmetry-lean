module

public import QS.Proofs.MixedArcCorrection
public import QS.Data.MixedArcCurveRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! The regular-time test on the unreduced rows. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

namespace Pole

variable {v : Place K} {c : Profile} {w iw m f x y : K} (p : Pole v c w iw m f x y)

include p

theorem regular_jets (ht : v.θ = 1/2) {F : K} (hf : v.Bound F 0) :
    RegularJets v c x⁻¹ w iw m F (fun i => v.D^[i] x) (fun i => v.D^[i] y) := by
  have ht' := p.reg_t ht
  have hm := p.regular_m (by linarith)
  have hx0 : v.Second x⁻¹ 1 x 1 0 := by
    refine ⟨ht', v.one.bound, v.zero _, ?_⟩
    simp only [zpow_one, mul_inv_cancel₀ p.hx.ne, zero_mul, add_zero, sub_self]
    exact v.tiny _
  have hc := p.reg_c ht
  have hm' := mul_mem (v.L.algebraMap_mem c.e) p.mm
  have h2 : v.Second x⁻¹ 3 (v.D (v.D x)) 2 (-3 * algebraMap ℝ K c.e * m) := by
    apply (next_jet ht (inv_mem p.mx) hc.bound (p.reg_dt ht) (n := 1)
      (p.reg_dx ht) (v.power.closed _ p.mx) (one_mem _) v.hd.one (neg_mem hm')).congr <;> ring
  have h3 : v.Second x⁻¹ 4 (v.D (v.D (v.D x))) 6 (-12 * algebraMap ℝ K c.e * m) := by
    apply (next_jet ht (inv_mem p.mx) hc.bound (p.reg_dt ht) (n := 2) h2
      (v.power.closed _ (v.power.closed _ p.mx)) (ofNat_mem _ 2) (v.hd.ofNat 2)
      (mul_mem (mul_mem (neg_mem (ofNat_mem _ 3)) (v.L.algebraMap_mem _)) p.mm)).congr <;> ring
  have h4 : v.Second x⁻¹ 5 (v.D (v.D (v.D (v.D x)))) 24 (-60 * algebraMap ℝ K c.e * m) := by
    apply (next_jet ht (inv_mem p.mx) hc.bound (p.reg_dt ht) (n := 3) h3
      (v.power.closed _ (v.power.closed _ (v.power.closed _ p.mx))) (ofNat_mem _ 6) (v.hd.ofNat 6)
      (mul_mem (mul_mem (neg_mem (ofNat_mem _ 12)) (v.L.algebraMap_mem _)) p.mm)).congr <;> ring
  have h5 : v.Second x⁻¹ 6 (v.D (v.D (v.D (v.D (v.D x))))) 120
      (-360 * algebraMap ℝ K c.e * m) := by
    apply (next_jet ht (inv_mem p.mx) hc.bound (p.reg_dt ht) (n := 4) h4
      (v.power.closed _ (v.power.closed _ (v.power.closed _ (v.power.closed _ p.mx))))
      (ofNat_mem _ 24) (v.hd.ofNat 24)
      (mul_mem (mul_mem (neg_mem (ofNat_mem _ 60)) (v.L.algebraMap_mem _)) p.mm)).congr <;> ring
  have hy := p.regular_y (by linarith)
  have hys : ∀ i : ℕ, v.D^[i+1] y ∈ v.L ∧ v.Small (v.D^[i+1] y) (-(i+1:ℚ)/2) := by
    intro i
    induction i with
    | zero =>
      exact ⟨v.power.closed _ p.my, (hy.deriv_unit p.my).mono (by push_cast; linarith)⟩
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨v.power.closed _ ih.1, (ih.2.deriv ih.1).mono (by push_cast; linarith)⟩
  have hy' (i : ℕ) : v.First x⁻¹ (↑(i+1 : ℕ)) (v.D^[i+1] y) 0 := by
    refine ⟨ht', v.zero _, ?_⟩
    rw [sub_zero, zpow_natCast]
    exact ((hys i).2.mul (ht'.bound.pow (i+1))).mono (by push_cast; linarith)
  exact ⟨ht', p.reg_w ht, p.reg_iw ht, ht'.first hm, ht'.first hf, hx0, ht'.first hy,
    p.reg_dx ht, hy' 0, h2, hy' 1, h3, hy' 2, h4, hy' 3, h5, hy' 4⟩

theorem regular_false (ht : 0 < v.θ) : False := by
  have he := p.regular_half ht
  -- fd2 is independent of f. First evaluate it with an arbitrary bounded argument.
  have hdf : v.Bound (v.D f) 0 := by
    rw [p.arc.df]
    exact (p.regular_jets he (v.zero 0)).fd_bound
  have hf : v.Bound f 0 := by
    simpa only [neg_add_cancel] using (hdf.mono (q := -v.θ) (by linarith)).primitive p.mf le_rfl
  have h := p.regular_jets he hf
  have h31 := h.r31_expansion.coeff p.arc.r31
  have h43 := h.r43_expansion.coeff p.arc.r43
  have h0 : v.Exact (-(160 * algebraMap ℝ K c.e * m)) 0 := by
    rw [mul_assoc]
    simpa using ((v.num 160).mul (p.reg_c he)).neg
  apply h0.absurd
  convert h43.add (((v.num 2).bound.mulS h31).mono (by norm_num)) using 1
  ring

end Pole

end
end QS.RankMixed.MixedArc
