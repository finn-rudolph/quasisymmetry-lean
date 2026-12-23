module

public import QS.Proofs.MixedArcLinePlace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Radial power rule on the coefficients, with the order fixed by the chart. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
variable {v : Place K} {I w iw m f x y B R U : K} {D : K → K} {c : Profile}
variable {F : IntermediateField ℝ K} {d r : ℚ}

open QS.MomentField.Puiseux

namespace LineAt

variable (z : LineAt v I c w iw m f x y F B R U)
include z


theorem radial_at :
    ∃ u : Place K, u.ord = v.ord ∧ u.D = radial v.D x ∧ u.Exact w (-1) ∧
      u.θ = 0 ∧ w ∈ u.L ∧ B ∈ u.L ∧ m ∈ u.L := by
  let d := radial v.D x
  have hC := z.s.sys.hC
  have hx := z.s.sys.hx
  have hd : IsComplexConstants d I := by
    refine ⟨radial_deriv hC.deriv x,hC.I_sq,?_,?_⟩
    · simp only [d,radial,hC.deriv_I,zero_div]
    · intro a ha
      exact hC.const _ ((div_eq_zero_iff.mp ha).resolve_right hx)
  have hdw : d w = 2*w := by simp [d,radial,z.s.sys.arc.dw,hx]
  have hw := z.hw.ne
  have hB := z.s.mb
  have hm := z.s.mm
  let H := IntermediateField.adjoin ℝ ({I,w,B,m} : Set K)
  let L := closure (coeff I w)
  have hiF : I ∈ H := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hwF : w ∈ H := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hgF : B ∈ H := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hmF : m ∈ H := IntermediateField.subset_adjoin ℝ _ (by simp)
  have hiL : I ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hwL : w ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hFL : H ≤ L := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with h1|h1|h1|h1 <;> rw [h1]
    exacts [hiL,hwL,hB,hm]
  have halg : ∀ z ∈ H, IsAlgebraic (coeff I w) z :=
    fun z hz => in_closure.mp (hFL hz)
  have hcl := deriv_field hd hiF hwF (by rw [hdw]; exact mul_mem (ofNat_mem _ 2) hwF) halg
  have hne : d w ≠ 0 := by rw [hdw]; exact mul_ne_zero two_ne_zero hw
  let o := v.ord
  have ho := v.ho
  have ow := z.hw.ord_eq
  have hI : IntermediateField.adjoin ℝ ({I} : Set K) ≤ unitBase I U := by
    apply IntermediateField.adjoin.mono
    simp
  have hk : ∀ a ∈ IntermediateField.adjoin ℝ ({I} : Set K), a ≠ 0 → o a = 0 :=
    fun a ha => z.pp.unit a (hI ha)
  have hfg : ∃ S : Set K, S.Finite ∧ H = IntermediateField.adjoin ℝ S :=
    ⟨{I,w,B,m}, by simp, rfl⟩
  obtain ⟨u,θ,σ,hp⟩ := exists_power_rule hd.deriv hd.I_sq hd.deriv_I hiF hfg hcl
    hwF hne halg ho hk ⟨w,hwF,hw,by rw [ow]; norm_num⟩
  let v : Place K := ⟨d,hd.deriv,H,I,o,ho,hk,u,θ,σ,hp⟩
  have hwe : v.Exact w (-1) := ⟨hw,ow⟩
  refine ⟨v,rfl,rfl,hwe,?_,hwF,hgF,hmF⟩
  have h := hwe.deriv hwF (by norm_num)
  rw [show v.D w = 2*w from hdw] at h
  have := h.eq ((v.num 2).mul hwe)
  linarith


theorem finite (hb : v.Bound B 0) : v.Bound m 0 ∧ v.Small R 0 := by
  obtain ⟨u,ho,hd,hw,ht,-,mb,mm⟩ := z.radial_at
  have h : u.Bound B 0 := by unfold Place.Bound; rw [ho];exact hb
  have hm : u.Bound (u.D m) 0 := by
    rw [hd,z.s.dm]
    exact (((u.num 2).bound.mul h).div hw).mono (by norm_num)
  have ha := hm.primitive mm (by rw [ht]; norm_num)
  have hr := h.deriv_unit mb
  rw [ht,add_zero,Place.Bound,ho] at ha
  rw [ht,neg_zero,hd,z.s.db,Place.Small,ho] at hr
  exact ⟨ha,hr⟩

theorem infinite {l : ℚ} (hl : 0 < l) (hb : v.Exact B (-l)) :
    v.Bound m (-(l+1)) ∧ v.Small (R-2*(l:K)*B) (-l) := by
  obtain ⟨u,ho,hd,hw,ht,mw,mb,mm⟩ := z.radial_at
  have h : u.Exact B (-l) := ⟨hb.ne,by rw [ho,hb.ord_eq]⟩
  have hm : u.Bound (u.D m) (-(l+1)) := by
    rw [hd,z.s.dm]
    exact (((u.num 2).bound.mul h.bound).div hw).mono (by linarith)
  have ha := hm.primitive mm (by rw [ht]; linarith)
  rw [ht,add_zero,Place.Bound,ho] at ha
  refine ⟨ha,?_⟩
  have hu : u.Small (2+u.u) 0 := by
    have h1 := Place.Bound.small (v := u) (u.power.rule w mw hw.ne)
      (q := -1) (by rw [ht,hw.ord_eq]; linarith [u.power.sigma_pos])
    have dw : u.D w = 2*w := by rw [hd]; simp [radial,z.s.sys.arc.dw,z.s.sys.hx]
    rw [dw,hw.ord_eq,Rat.cast_neg,Rat.cast_one,show 2*w- -1*u.u*w = w*(2+u.u) by ring] at h1
    exact (h1.cancel hw).mono (by norm_num)
  have h1 := Place.Bound.small (v := u) (u.power.rule B mb hb.ne)
    (q := -l) (by rw [ht,h.ord_eq]; linarith [u.power.sigma_pos])
  rw [hd,z.s.db,h.ord_eq,Rat.cast_neg] at h1
  have h2 : u.Small (R-2*(l:K)*B) (-l) := by
    convert h1.sub (((hu.mul (u.rat l)).mul h.bound).mono (by linarith)) using 1
    ring
  rw [Place.Small,ho] at h2
  exact h2

end LineAt

end
end QS.RankMixed.MixedArc
