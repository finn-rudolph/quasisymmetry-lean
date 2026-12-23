module

public import QS.Lib.ClockCurveExclusionRamification
public import QS.Lib.ClockCurveExclusionFourth
import QS.Lib.MomentFieldPowerPlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Differentiating at an ordinary curvature pole

Use the logarithmic derivative P of k as the unit of speed. For each
element f we work in a separate finite field containing k,z,f. Dividing
the two power rules by P removes the ramification index from every jet.
-/

@[expose] public section

namespace QS.ClockCurve.Curve

open TaylorField LaurentSeries MomentField ActiveClock IntermediateField Ramification
open ParticularConic (constants ii)

noncomputable section

structure OrdinaryPole (u : Curve) (v : Place) : Prop where
  phase : v.o u.z = 0
  pole : v.o u.k < 0

namespace OrdinaryPole

variable {u : Curve} {v : Place} (h : OrdinaryPole u v) {f y : Ser}

def rate (u : Curve) (v : Place) (f : Ser) : ℚ := v.o f / v.o u.k

def slope (u : Curve) (v : Place) : ℚ := rate u v u.P

theorem nP (u : Curve) : u.P ≠ 0 := div_ne_zero u.moving u.nk

theorem P_mem (u : Curve) : u.P ∈ u.E := div_mem (u.E_closed _ u.state.1) u.state.1

theorem k_D (u : Curve) : derivative ℂ u.k = u.P * u.k :=
  (div_mul_cancel₀ _ u.nk).symm

include h

omit h in
private theorem finite (hf : f ∈ u.E) :
    ∃ L : IntermediateField ℝ Ser, f ∈ L ∧ u.k ∈ L ∧ u.z ∈ L ∧ ii ∈ L ∧
      (∃ S : Set Ser, S.Finite ∧ L = adjoin ℝ S) ∧
      (∀ a ∈ L, IsAlgebraic (adjoin ℝ ({ii,u.z} : Set Ser)) a) ∧
      (∀ a ∈ L, derivative ℂ a ∈ L) := by
  let L := adjoin ℝ ({f,u.k,ii,u.z} : Set Ser)
  let B := adjoin ℝ ({ii,u.z} : Set Ser)
  have hl : hull u.z u.k ≤ L :=
    adjoin_le_iff.mpr (Set.Subset.trans (Set.subset_insert _ _) (subset_adjoin _ _))
  have hb : B ≤ L := le_trans (show B ≤ hull u.z u.k from
    adjoin_le_iff.mpr (Set.Subset.trans (Set.subset_insert _ _) (subset_adjoin _ _))) hl
  have ha := u.mem_E.mp u.state.1
  have ht := u.mem_E.mp hf
  have hY : f ∈ L := subset_adjoin _ _ (Set.mem_insert _ _)
  refine ⟨L,hY,subset_adjoin _ _ (by simp),subset_adjoin _ _ (by simp),
    subset_adjoin _ _ (by simp),⟨{f,u.k,ii,u.z},by simp,rfl⟩,?_,?_⟩
  · apply algebraic_adjoin_le
    rintro a (rfl | hh)
    · exact algebraic_real ht
    exact hull_alg ha _ (subset_adjoin _ _ hh)
  have hr (r : ℝ) : derivative ℂ (algebraMap ℝ Ser r) ∈ L := by
    exact (show derivative ℂ (algebraMap ℝ Ser r) = 0 from constants.deriv.const r).symm ▸ zero_mem L
  refine laurentD.adjoin_mem le_rfl hr ?_
  rintro a (rfl | hh)
  · have hl' : hull u.z a ≤ L := by
      apply adjoin_le_iff.mpr
      rintro _ (rfl | hj)
      · exact hY
      exact hb (subset_adjoin _ _ hj)
    exact hl' (hull_closed u.Dz ht _ (subset_adjoin _ _ (Set.mem_insert _ _)))
  exact hl (hull_closed u.Dz ha _ (subset_adjoin _ _ hh))

theorem value (hf : f ∈ u.E) (hr : f ∈ v.reg) : ∃ a, Near v f a := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨L,hy,hk,_,hi,hfg,ha,_⟩ := finite hf
  obtain ⟨τ,hτ,hτ0,hpos,hdisc⟩ := exists_uniformizer constants.deriv constants.deriv_I
    hi hfg ha v.law v.triv_real ⟨u.k,hk,u.nk,h.pole.ne⟩
  obtain ⟨a,ha,hsmall⟩ := exists_residue constants.I_sq hi ha v.law v.triv_real
    hτ hτ0 hpos hdisc f hy hr
  obtain ⟨t,rfl⟩ := constants_real ha
  exact ⟨t,Higher.of_ge hsmall hpos⟩

private theorem rule (hf : f ∈ u.E) :
    ∃ (L : IntermediateField ℝ Ser) (a : Ser) (σ : ℚ), f ∈ L ∧ u.k ∈ L ∧ u.z ∈ L ∧
      IsPowerRule v.o (derivative ℂ) L a (-v.o u.P) σ := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨L,hy,hk,hz,hi,hfg,ha,hc⟩ := finite hf
  have dz : derivative ℂ u.z ≠ 0 := by
    rw [u.Dz]
    exact mul_ne_zero ((map_ne_zero c).mpr (mul_ne_zero Complex.I_ne_zero u.nn)) u.nz
  obtain ⟨a,θ,σ,hh⟩ := exists_power_rule constants.deriv constants.I_sq constants.deriv_I
    hi hfg hc hz dz ha v.law v.triv_real ⟨u.k,hk,u.nk,h.pole.ne⟩
  have he := (hh.ord_deriv v.law v.triv_real hk u.nk h.pole.ne).2
  change v.o (derivative ℂ u.k) = _ at he
  rw [k_D,v.law.mul _ _ (nP u) u.nk] at he
  have ht : θ = -v.o u.P := by linarith
  subst θ
  exact ⟨L,a,σ,hy,hk,hz,hh⟩

theorem P_pole : v.o u.P < 0 := by
  obtain ⟨_,_,_,_,_,hz,hh⟩ := h.rule u.state.1
  have he := hh.ordGe_deriv_unit hz u.nz h.phase
  have hn := mul_ne_zero Complex.I_ne_zero u.nn
  rw [u.Dz] at he
  have ho := he.resolve_left (mul_ne_zero ((map_ne_zero c).mpr hn) u.nz)
  rw [v.law.mul _ _ ((map_ne_zero c).mpr hn) u.nz,v.trivial _ hn,h.phase] at ho
  linarith [hh.sigma_pos]

theorem positive : 0 < slope u v := div_pos_of_neg_of_neg h.P_pole h.pole

theorem log (hf : f ∈ u.E) (hn : f ≠ 0) :
    Near v (derivative ℂ f / f / u.P) (rate u v f) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  obtain ⟨L,a,σ,hy,hk,_,hh⟩ := h.rule hf
  have hl {y : Ser} (ha : y ∈ L) (hn' : y ≠ 0) :
      v.small (derivative ℂ y/y/u.P - v.o y * (a/u.P)) := by
    have e : derivative ℂ y/y/u.P - v.o y * (a/u.P) =
        (derivative ℂ y - v.o y * a * y)/(y*u.P) := by
      have hp := nP u
      field_simp
    rw [e]
    have hb := hh.rule y ha hn'
    by_cases hz : derivative ℂ y - v.o y * a * y = 0
    · rw [hz,zero_div]; exact Or.inl rfl
    have ho := hb.resolve_left hz
    exact Or.inr (by
      rw [v.law.div hz (mul_ne_zero hn' (nP u)),v.law.mul _ _ hn' (nP u)]
      linarith [hh.sigma_pos])
  have ht := hl hk u.nk
  rw [k_D,mul_div_cancel_right₀ _ u.nk,div_self (nP u)] at ht
  unfold Near
  convert (hl hy hn).sub (ht.mul (v.const (rate u v f))) using 1
  have hv : (v.o u.k:Ser) ≠ 0 := Rat.cast_ne_zero.mpr h.pole.ne
  rw [rate,map_ratCast,Rat.cast_div]
  field_simp
  ring

theorem D_small (hf : f ∈ u.E) (hr : f ∈ v.reg) : v.small (derivative ℂ f / u.P) := by
  by_cases hn : f = 0
  · rw [hn,map_zero,zero_div]; exact Or.inl rfl
  have hl := h.log hf hn
  by_cases ho : v.o f = 0
  · rw [rate,ho,zero_div,Rat.cast_zero] at hl
    simpa only [div_right_comm (derivative ℂ f) f u.P,div_mul_cancel₀ _ hn] using
      (Near.zero.mp hl).mul hr
  have hs : v.small f := Or.inr (lt_of_le_of_ne ((v.mem.mp hr).resolve_left hn) (Ne.symm ho))
  simpa only [div_right_comm (derivative ℂ f) f u.P,mul_div_cancel₀ _ hn] using hs.mul hl.reg

theorem mode (j m : ℕ) (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    u.cosMode j m ∈ v.reg ∧ u.sinMode j m ∈ v.reg := by
  have hp : u.cosMode j m + c Complex.I*u.sinMode j m ∈ v.reg := by
    rw [u.plus hj hm]
    exact v.reg.mul_mem (v.const _) (v.reg.pow_mem (show u.z ∈ v.reg from Or.inr h.phase.ge) _)
  have hn : u.cosMode j m - c Complex.I*u.sinMode j m ∈ v.reg := by
    rw [u.minus hj hm]
    exact v.reg.mul_mem (v.const _) (v.reg.pow_mem (v.inv_mem h.phase.le) _)
  have a := v.div_const (v.reg.add_mem hp hn) 2
  have b := v.div_const (v.reg.sub_mem hp hn) (2*Complex.I)
  rw [map_ofNat,show ∀ x y : Ser, x+y+(x-y) = x*2 by intros; ring,
    mul_div_cancel_right₀ _ two_ne] at a
  rw [map_mul,map_ofNat,show ∀ x y t : Ser, x+t*y-(x-t*y) = y*(2*t) by intros; ring,
    mul_div_cancel_right₀ _ (mul_ne_zero two_ne ((map_ne_zero c).mpr Complex.I_ne_zero))] at b
  exact ⟨a,b⟩

end OrdinaryPole

end

end QS.ClockCurve.Curve
