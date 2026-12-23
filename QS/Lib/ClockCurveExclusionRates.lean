module

public import QS.Lib.ClockCurveExclusionOrdinary
public import QS.Lib.ClockCurveExclusionTerms
import QS.Lib.MomentFieldPowerPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Regularity of the derivative of A at a zero of K. Compare orders of derivatives of K and A²+1
in one finite field. -/

public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries MomentField ActiveClock IntermediateField
open ParticularConic (constants ii)

variable {u : Curve} {p : Place}

theorem derivative_comparison {y : Ser} (hy : y ∈ u.E) (hk : 0 < p.o u.K)
    (hd : derivative ℂ u.K ∈ p.reg) (he : OrdGe p.o y (p.o u.K)) :
    derivative ℂ y ∈ p.reg := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let L := adjoin ℝ ({y,u.K,ii,u.z} : Set Ser)
  let B := adjoin ℝ ({ii,u.z} : Set Ser)
  have hl : hull u.z u.K ≤ L :=
    adjoin_le_iff.mpr (Set.Subset.trans (Set.subset_insert _ _) (subset_adjoin _ _))
  have hb : B ≤ L := le_trans (show B ≤ hull u.z u.K from
    adjoin_le_iff.mpr (Set.Subset.trans (Set.subset_insert _ _) (subset_adjoin _ _))) hl
  have hz : u.z ∈ L := subset_adjoin _ _ (by simp)
  have hi : ii ∈ L := subset_adjoin _ _ (by simp)
  have hK : u.K ∈ L := subset_adjoin _ _ (by simp)
  have hY : y ∈ L := subset_adjoin _ _ (Set.mem_insert _ _)
  have ha := u.mem_E.mp (show u.K ∈ u.E from pow_mem u.state.1 2)
  have ht := u.mem_E.mp hy
  have ha' : ∀ f ∈ L, IsAlgebraic B f := by
    apply algebraic_adjoin_le
    rintro f (hf | hh)
    · subst f
      exact algebraic_real ht
    exact hull_alg ha _ (subset_adjoin _ _ hh)
  have hc : ∀ f ∈ L, derivative ℂ f ∈ L := by
    have hr (r : ℝ) : derivative ℂ (algebraMap ℝ Ser r) ∈ L := by
      exact (show derivative ℂ (algebraMap ℝ Ser r) = 0 from constants.deriv.const r).symm ▸ zero_mem L
    refine laurentD.adjoin_mem le_rfl hr ?_
    rintro f (hf | hh)
    · subst f
      have hl' : hull u.z y ≤ L := by
        apply adjoin_le_iff.mpr
        rintro _ (rfl | h)
        · exact hY
        exact hb (subset_adjoin _ _ h)
      exact hl' (hull_closed u.Dz ht _ (subset_adjoin _ _ (Set.mem_insert _ _)))
    exact hl (hull_closed u.Dz ha _ (subset_adjoin _ _ hh))
  have hfg : ∃ S : Set Ser, S.Finite ∧ L = adjoin ℝ S :=
    ⟨{y,u.K,ii,u.z},by simp,rfl⟩
  have dz : derivative ℂ u.z ≠ 0 := by
    rw [u.Dz]
    exact mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero Complex.I_ne_zero u.nn)) u.nz
  obtain ⟨a,θ,σ,hh⟩ := exists_power_rule constants.deriv constants.I_sq constants.deriv_I
    hi hfg hc hz dz ha' p.law p.triv_real ⟨u.K,hK,u.nK,hk.ne'⟩
  obtain ⟨hn,ho⟩ := hh.ord_deriv p.law p.triv_real hK u.nK hk.ne'
  have hp := (p.mem.mp hd).resolve_left hn
  exact (hh.ordGe_deriv p.law p.triv_real (map_zero (derivative ℂ)) hY he).mono (ho ▸ hp)

theorem zero_angle (ho : u.Clean) (hp : p.o u.z = 0) (hk : 0 < p.o u.k)
    (hd : derivative ℂ u.K ∈ p.reg) : derivative ℂ u.A ∈ p.reg := by
  have hm : u.A ∈ u.E := div_mem
    (mul_mem (pow_mem u.state.1 2) u.state.2.2.2.1) (C_mem _ _)
  have hy : u.A^2+1 ∈ u.E := add_mem (pow_mem hm _) (one_mem _)
  have hh : 0 < p.o u.K := by
    rw [K,p.law.pow u.nk]
    exact mul_pos (by norm_num) hk
  have hr := p.reg.sub_mem (p.reg.mul_mem (ofNat_mem _ 2) (ho.2 p hp)) (ho.1 p hp)
  have he : u.K*(2*u.F-u.K) = u.A^2+1 := by linear_combination u.F_id
  have hs := (show p.small u.K from Or.inr hh).mul hr
  have hf : OrdGe p.o (u.A^2+1) (p.o u.K) := by
    rw [← he]
    simpa only [add_zero] using p.law.ge_mul
      (OrdGe.of_eq (rfl : p.o u.K = _)) (p.mem.mp hr)
  have hj := derivative_comparison hy hh hd hf
  rw [he] at hs
  have hn : ¬ p.small u.A := by
    intro hx
    have hi := hs.sub (hx.mul hx.regular)
    rw [← pow_two,add_sub_cancel_left,← map_one c] at hi
    exact one_ne_zero hi.const_zero
  have hn' : u.A ≠ 0 := fun e => hn (Or.inl e)
  have ht := p.inv_mem (le_of_not_gt fun h => hn (Or.inr h))
  rw [map_add,derivative_pow,derivative_one,add_zero] at hj
  norm_num only [Nat.cast_one,pow_one,one_add_one_eq_two] at hj
  have hw := p.div_const (p.reg.mul_mem ht hj) 2
  rw [map_ofNat,show u.A⁻¹*(2*u.A*derivative ℂ u.A) = derivative ℂ u.A*2 by
    rw [mul_assoc,mul_left_comm,inv_mul_cancel_left₀ hn']; ring,
    mul_div_cancel_right₀ _ two_ne] at hw
  exact hw

theorem unit_angle (ho : u.Clean) (hp : p.o u.z = 0)
    (hx : u.p ∈ p.reg) (hy : u.Y ∈ p.reg) : derivative ℂ u.A ∈ p.reg := by
  have h : u.cross ∈ p.reg := by
    rw [cross,show u.K*u.x = u.A*c u.n by rw [A,div_mul_cancel₀ _ u.cn]]
    exact p.reg.add_mem (p.reg.mul_mem (p.reg.mul_mem (ho.A_ord p hp) (p.const _)) hx)
      (p.reg.mul_mem (p.const _) hy)
  have hf := p.reg.mul_mem (ofNat_mem _ 2) (ho.2 p hp)
  have ha := p.reg.sub_mem (p.reg.mul_mem (ofNat_mem _ 2) h)
    (p.reg.mul_mem (p.reg.pow_mem (p.const u.n) 2)
      (p.reg.sub_mem hf (p.reg.mul_mem (ofNat_mem _ 2) (ho.1 p hp))))
  change 2*u.cross-c u.n^2*(u.f-2*u.K) ∈ p.reg at ha
  rw [u.cross_eq,add_sub_cancel_right] at ha
  simpa only [mul_div_cancel_left₀ _ u.cn] using p.div_const ha u.n

end QS.ClockCurve.Curve
