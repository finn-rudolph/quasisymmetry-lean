module

public import QS.Lib.ClockCurveBranchRational
public import QS.Lib.ClockCurveExclusionRamification
public import QS.Lib.ClockCurveExclusionOrdinary
import QS.Lib.MomentFieldPowerRational
import QS.Lib.MomentFieldPowerCore
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Rational functions at ordinary places of the clock. Each rational pole
lies over some nonzero a, and the parameter z-a works independently of
the ambient ramification. -/

@[expose] public section

namespace QS.ClockCurve.Curve.PhaseTest

open TaylorField LaurentSeries ActiveClock MomentField IntermediateField Ramification Branch
open scoped ComplexConjugate

noncomputable section

variable {u : Curve} {v w : Place} {a b d j r L : ℂ} {f g t : Ser}

theorem rational_factors {P : Ser → Prop} (hc : ∀ a : ℂ, a ≠ 0 → P (c a))
    (hz : ∀ a : ℂ, P (u.z-c a)) (hm : ∀ x y, P x → P y → P (x*y))
    (hd : ∀ x y, P x → P y → P (x/y)) (hf : f ∈ rational u) (hn : f ≠ 0) : P f := by
  have hp (p : Polynomial ℂ) : Polynomial.aeval u.z p ≠ 0 → P (Polynomial.aeval u.z p) := by
    have hs := IsAlgClosed.splits p
    induction hs using Submonoid.closure_induction with
    | mem p h =>
      rcases h with ⟨x,rfl⟩ | ⟨x,rfl⟩
      · rw [Polynomial.aeval_C,algebraMap_C]
        exact fun h => hc x ((map_ne_zero c).mp h)
      · rw [map_add,Polynomial.aeval_X,Polynomial.aeval_C,algebraMap_C]
        exact fun _ => by simpa only [map_neg,sub_neg_eq_add] using hz (-x)
    | one => rw [map_one]; exact fun _ => by simpa using hc 1 one_ne_zero
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact fun h => hm _ _ (hx (left_ne_zero_of_mul h)) (hy (right_ne_zero_of_mul h))
  obtain ⟨p,q,rfl⟩ := (mem_adjoin_simple_iff ℂ _).mp hf
  exact hd _ _ (hp p (fun h => hn (by rw [h,zero_div]))) (hp q (fun h => hn (by rw [h,div_zero])))

theorem sep (u : Curve) (a : ℂ) : u.z-c a ≠ 0 := by
  intro h
  exact u.phase.tr (by rw [sub_eq_zero.mp h,← algebraMap_C]; apply isAlgebraic_algebraMap)

structure At (u : Curve) (v : Place) (a : ℂ) : Prop where
  nz : a ≠ 0
  z : Near v u.z a

theorem center (hv : v.o u.z = 0) (hf : f ∈ rational u) (hp : f ∉ v.reg) :
    ∃ a : ℂ, At u v a := by
  have hn : f ≠ 0 := fun h => hp (Or.inl h)
  by_contra ht
  apply hp
  right
  exact le_of_eq (rational_factors (P := fun x => x ≠ 0 ∧ v.o x = 0)
    (fun a h => ⟨(map_ne_zero c).mpr h, v.trivial _ h⟩) (fun a => by
      have hh := sep u a
      refine ⟨hh,le_antisymm (le_of_not_gt fun h => ht ⟨a,?_,Or.inr h⟩)
        ((v.mem.mp (v.reg.sub_mem (Or.inr hv.ge : u.z ∈ v.reg) (v.const a))).resolve_left hh)⟩
      rintro rfl
      rw [map_zero,sub_zero,hv] at h
      exact lt_irrefl _ h)
    (fun _ _ h g => ⟨mul_ne_zero h.1 g.1,by rw [v.law.mul _ _ h.1 g.1,h.2,g.2,add_zero]⟩)
    (fun _ _ h g => ⟨div_ne_zero h.1 g.1,by rw [v.law.div h.1 g.1,h.2,g.2,sub_zero]⟩)
    hf hn).2.symm

namespace At
variable (h : At u v a)
include h

theorem ord : v.o u.z = 0 := (Place.small.unit h.z h.nz).2
theorem pos : 0 < v.o (u.z-c a) := h.z.resolve_left (sep u a)

theorem bar : At u v.bar (conj a)⁻¹ := by
  refine ⟨inv_ne_zero ((map_ne_zero _).mpr h.nz), ?_⟩
  have hh := h.z.inv h.nz
  change _ = 0 ∨ 0 < v.o (laurentConj _)
  rw [map_sub,u.phase.star,conj_c,map_inv₀ (starRingEnd ℂ),starRingEnd_self_apply]
  exact Or.inr (hh.resolve_left (by
    rw [map_inv₀,sub_eq_zero,inv_inj]; exact sub_ne_zero.mp (sep u a)))

theorem eq (h' : At u v b) : a = b := h.z.eq h'.z

theorem same (h' : At u w a) (hf : f ∈ rational u) : f ∈ v.reg ↔ f ∈ w.reg := by
  by_cases hn : f = 0
  · simp [hn]
  have he : v.o f * w.o (u.z-c a) = w.o f * v.o (u.z-c a) := by
    refine (rational_factors (P := fun x => x ≠ 0 ∧
      v.o x * w.o (u.z-c a) = w.o x * v.o (u.z-c a)) ?_ ?_ ?_ ?_ hf hn).2
    · exact fun b hb => ⟨(map_ne_zero c).mpr hb, by rw [v.trivial _ hb,w.trivial _ hb]; ring⟩
    · intro b
      refine ⟨sep u b,?_⟩
      by_cases e : a = b
      · subst b; ring
      rw [(Place.small.unit (h.z.sub (Near.const v b)) (sub_ne_zero.mpr e)).2,
        (Place.small.unit (h'.z.sub (Near.const w b)) (sub_ne_zero.mpr e)).2]; ring
    · intro x y hx hy
      exact ⟨mul_ne_zero hx.1 hy.1,by rw [v.law.mul _ _ hx.1 hy.1,w.law.mul _ _ hx.1 hy.1,
        add_mul,add_mul,hx.2,hy.2]⟩
    · intro x y hx hy
      exact ⟨div_ne_zero hx.1 hy.1,by rw [v.law.div hx.1 hy.1,w.law.div hx.1 hy.1,
        sub_mul,sub_mul,hx.2,hy.2]⟩
  simp only [Place.mem,OrdGe,hn,false_or]
  rw [← mul_nonneg_iff_of_pos_right h'.pos,he,mul_nonneg_iff_of_pos_right h.pos]

theorem residue (hf : f ∈ rational u) (hr : f ∈ v.reg) : ∃ b, Near v f b := by
  have hf' : f ∈ adjoin ℂ {u.z-c a} := by
    refine (show rational u ≤ adjoin ℂ {u.z-c a} from adjoin_le_iff.mpr ?_) hf
    rintro z rfl
    simpa using add_mem (mem_adjoin_simple_self ℂ (u.z-c a)) (C_mem _ a)
  exact v.residue (algebraic_of_mem hf') hr (sep u a) h.pos.ne'

theorem power :
    (∀ x ∈ rational u, x ≠ 0 → ∃ k : ℤ, v.o x = k*v.o (u.z-c a)) ∧
    (∀ x ∈ rational u, x ∈ v.reg → derivative ℂ x ∈ v.reg) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  let B := adjoin ℝ ({ParticularConic.ii,u.z-c a} : Set Ser)
  have hi : ParticularConic.ii ∈ B := subset_adjoin _ _ (Set.mem_insert _ _)
  have hz : u.z ∈ B := by
    have hm : u.z-c a ∈ B := subset_adjoin _ _ (by simp)
    have hc := ParticularConic.complexIn hi a
    rw [algebraMap_C] at hc
    simpa using add_mem hm hc
  have sub (x : Ser) (hx : x ∈ rational u) : x ∈ B := by
    induction hx using IntermediateField.adjoin_induction with
    | mem b hb => rwa [Set.mem_singleton_iff.mp hb]
    | algebraMap a => exact ParticularConic.complexIn hi a
    | add _ _ _ _ h g => exact add_mem h g
    | mul _ _ _ _ h g => exact mul_mem h g
    | inv _ _ h => exact inv_mem h
  have hs := powerRule_of_structure ParticularConic.constants.deriv v.law (sep u a) h.pos
    (F := ↑(rational u)) (fun x hx => exists_zpow_mul_unit ParticularConic.constants.deriv
      ParticularConic.constants.deriv_I v.law v.triv_real (sep u a) h.pos (sub x hx))
  have hd : v.o (ParticularConic.D (u.z-c a)) = 0 := by
    change v.o (derivative ℂ _) = _
    have hn := mul_ne_zero Complex.I_ne_zero u.nn
    rw [map_sub,derivative_C,sub_zero,u.Dz,v.law.mul _ _ ((map_ne_zero c).mpr hn) u.nz,
      v.trivial _ hn,h.ord,zero_add]
  rw [hd] at hs
  exact ⟨hs.1,hs.2.2⟩

theorem Dreg (hf : f ∈ rational u) (hr : f ∈ v.reg) : derivative ℂ f ∈ v.reg :=
  h.power.2 _ hf hr

theorem small_div (hf : f ∈ rational u) (hs : v.small f) : f / (u.z-c a) ∈ v.reg := by
  by_cases hn : f = 0
  · simp [hn]
  obtain ⟨k,hk⟩ := h.power.1 _ hf hn
  have hp := hs.resolve_left hn
  rw [hk] at hp
  have hk' : (0 : ℤ) < k := by exact_mod_cast pos_of_mul_pos_left hp h.pos.le
  exact Or.inr (by rw [v.law.div hn (sep u a),hk,sub_nonneg]; exact
    le_mul_of_one_le_left h.pos.le (by exact_mod_cast (show (1:ℤ) ≤ k by omega)))

theorem simple (hf : f ∈ rational u) (hs : v.small f) (hd : ¬ v.small (derivative ℂ f)) :
    f ≠ 0 ∧ v.o f = v.o (u.z-c a) := by
  have hn : f ≠ 0 := by rintro rfl; exact hd (Or.inl (map_zero _))
  have hr := h.small_div hf hs
  have he := (v.mem.mp hr).resolve_left (div_ne_zero hn (sep u a))
  have hu : v.o (f/(u.z-c a)) = 0 := by
    symm
    refine he.eq_or_lt.resolve_right fun hp => hd ?_
    have ht := h.Dreg (div_mem hf (sub_mem (mem_adjoin_simple_self _ _) (C_mem _ _))) hr
    have hh : v.small (u.z-c a) := h.z
    have heq := congrArg (derivative ℂ) (div_mul_cancel₀ f (sep u a))
    rw [derivative_mul] at heq
    rw [← heq]
    refine Place.small.add ?_
      ((show v.small (f/(u.z-c a)) from Or.inr hp).mul
        (h.Dreg (sub_mem (mem_adjoin_simple_self _ _) (C_mem _ _)) hh.regular))
    rw [mul_comm]; exact hh.mul ht
  rw [v.law.div hn (sep u a),sub_eq_zero] at hu
  exact ⟨hn,hu⟩

theorem divide (ht : t ∈ rational u) (hs : v.small t) (hd : ¬ v.small (derivative ℂ t))
    (hf : f ∈ rational u) (hv : v.small f) : f/t ∈ v.reg := by
  obtain ⟨hn,ho⟩ := h.simple ht hs hd
  by_cases he : f = 0
  · simp [he]
  have hh := (v.mem.mp (h.small_div hf hv)).resolve_left (div_ne_zero he (sep u a))
  rw [v.law.div he (sep u a)] at hh
  exact Or.inr (by rw [v.law.div he hn,ho]; exact hh)

end At
end
end QS.ClockCurve.Curve.PhaseTest
