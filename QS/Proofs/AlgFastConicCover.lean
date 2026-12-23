module

public import QS.Proofs.AlgFastConicImage
public import QS.Lib.MomentFieldValuationGeneral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! A direction with only the coordinate of weight two nonzero
is impossible. This is purely a consequence of the quartic and
needs no derivative on the square-root cover. -/

@[expose] public section

namespace QS.Conic20

noncomputable section

open ParticularAlg ActiveClock ActiveClock.Polar IndependentClock MomentField
  IndependentClock.Pole.Formula

variable {K : Type} [Field K] {x : ℕ → K} {e : K}

theorem order_one : ∀ i ∈ Slice.weights, Shell.order i = 1 := by decide +kernel

theorem on_rates {R : Subring K}
    (hs : ∀ i ∈ slow, x i ∈ R) (hz : x 43 ∈ R)
    (hu : ∀ i ∈ Slice.weights, e*x i ∈ R) (hw : e^2*x 42 ∈ R) :
    Contains R (Shell.point e x) rates := by
  intro i hi
  by_cases hm : i ∈ Slice.weights
  · rw [Shell.point,order_one _ hm,pow_one]; exact hu _ hm
  by_cases h42 : i = 42
  · subst i; exact hw
  have hh : ∀ i ∈ rates, i ∉ Slice.weights → i ≠ 42 →
      Shell.order i = 0 ∧ (i = 43 ∨ i ∈ slow) := by decide +kernel
  obtain ⟨ho,hg⟩ := hh _ hi hm h42
  rw [Shell.point,ho,pow_zero,one_mul]
  exact hg.elim (fun h => h.symm ▸ hz) (hs _)

theorem pure_quartic [CharZero K] (hr : value x Shell.quartic = 0)
    (hu : ∀ i ∈ Slice.weights, x i = 0) : x 42^2 = 0 := by
  have h4 := hu 4 (by decide)
  have h5 := hu 5 (by decide)
  have h12 := hu 12 (by decide)
  have h40 := hu 40 (by decide)
  have h41 := hu 41 (by decide)
  norm_num [Shell.quartic,Shell.cubic,Shell.quadratic,Shell.mixed,Shell.base,Shell.p,
    Pole.Formula.x,t,a,b,s,add,mul,value,h4,h5,h12,h40,h41] at hr
  simpa using hr

theorem pure [CharZero K] {o : K → ℚ} (ho : IsOrder o)
    (j : ℂ →+* K) (hj : ∀ c, OrdGe o (j c) 0)
    (h : Identities x) (hs : ∀ i ∈ slow, OrdGe o (x i) 0)
    (hz : Higher o (x 43) 0) (he : Higher o e 0)
    (hu : ∀ i ∈ Slice.weights, Higher o (e*x i) 0)
    (hw : e^2*x 42 = 1) : False := by
  let R := ho.valuationSubring.toSubring
  let r : R := ⟨e,ho.mem_valuationSubring.mpr he.ge⟩
  have hr : Contains R (Shell.point r.val x) rates :=
    on_rates (fun i hi => ho.mem_valuationSubring.mpr (hs i hi))
      (ho.mem_valuationSubring.mpr hz.ge) (fun i hi => ho.mem_valuationSubring.mpr (hu i hi).ge) (hw.symm ▸ R.one_mem)
  have hc : (24:K)⁻¹ ∈ R := by
    have hh : j (24⁻¹) ∈ R := ho.mem_valuationSubring.mpr (hj _)
    rwa [map_inv₀,map_ofNat] at hh
  obtain ⟨y,l⟩ := Shell.lift_of (h.extend hc hr)
  obtain ⟨F,_,_,π,hπ,_⟩ := residue_field ho j hj
  let := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have h0 : π (y 43) = 0 := by
    rw [hπ,l 43 (by decide),Shell.point,show Shell.order 43 = 0 by decide,pow_zero,one_mul]
    exact hz
  have hk : Shell.Kill π r y := ⟨(hπ _).mpr he,by rw [h0,zero_mul],
    by rw [h0,zero_mul],by rw [h0,zero_mul]⟩
  have q := h.equations l hk (fun n hn => isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn))
  have hh (i : ℕ) (hi : i ∈ Slice.weights) : (π ∘ y) i = 0 := by
    have hv : ∀ i ∈ Slice.weights, i ∈ quad := by decide
    rw [Function.comp_apply,hπ,l i (hv _ hi),Shell.point,order_one _ hi,pow_one]
    exact hu _ hi
  have ht := pure_quartic q.quartic hh
  have hw' : y 42 = 1 := Subtype.ext ((l 42 (by decide)).trans hw)
  simp [hw'] at ht

end

/-! Find a linear pivot on the given Laurent field. A formal
square root is used only to rule out the pure weight-two point. -/

noncomputable section

open ParticularAlg ParticularAlg.Fast.Branch ActiveClock IndependentClock MomentField Pressure

variable {d : PressureData} {J : Set ℝ} {s : ℝ} {h : ParticularAlg.Chart d J s}
  {v : Place (polar h).k (polar h).G}

theorem guard_small (h : ParticularAlg.Chart d J s) (v : Place (polar h).k (polar h).G) :
    v.Small (state h 43) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  have he := (orbit h).guard
  rw [state_norm] at he
  have hz : state h 43 ≠ 0 := right_ne_zero_of_mul_eq_one
    (show (24*(polar h).G)*state h 43 = 1 by rw [mul_right_comm,he])
  have ht : (24:Germ) ≠ 0 := by norm_num
  have hh := congrArg v.o he
  rw [v.order.mul _ _ (mul_ne_zero ht hz) (polar h).hg,
    v.order.mul _ _ ht hz,v.trivial _ (ofNat_mem _ _) ht,v.pole,v.order.one] at hh
  exact .inr (by linarith)

theorem weight_two {q : ℚ} (hq : q < 0)
    (hb : ∀ i ∈ Slice.weights, OrdGe v.o (state h i) q) :
    OrdGe v.o (state h 42) (2*q) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  by_contra hh
  have hn := not_or.mp hh
  have hl := lt_of_not_ge hn.2
  let K := AlgebraicClosure Germ
  let f := algebraMap Germ K
  obtain ⟨o,ho,hf⟩ := exists_isOrder_extend_general f v.order
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f (state h 42)) (by decide : 0 < 2)
  have hz' : z ≠ 0 := by
    intro he
    apply (map_ne_zero f).mpr hn.1
    rw [← hz,he]; norm_num
  have he := congrArg o hz
  rw [ho.pow hz' 2,hf _ hn.1,Nat.cast_ofNat] at he
  have hm (a : Germ) (ha : a ∈ base (polar h).k) : OrdGe o (f a) 0 :=
    or_iff_not_imp_left.mpr fun hc => by
      have ha' : a ≠ 0 := (map_ne_zero f).mp hc
      rw [hf _ ha',v.trivial a ha ha']
  refine pure (e := z⁻¹) ho (f.comp (algebraMap ℂ Germ))
    (fun c => hm _ ((ParticularAlg.base (polar h).k).algebraMap_mem c)) ((orbit h).identities.map f)
    (fun i hi => hm _ (slow_base h hi)) ?_ ?_ ?_ ?_
  · rcases guard_small h v with hg|hg
    · exact .inl (by rw [Function.comp_apply,hg,map_zero])
    by_cases ha : state h 43 = 0
    · exact .inl (by rw [Function.comp_apply,ha,map_zero])
    exact .inr (by rw [Function.comp_apply,hf _ ha]; exact hg)
  · exact .inr (by rw [ho.inv hz']; linarith)
  · intro i hi
    by_cases hu : state h i = 0
    · exact .inl (by rw [Function.comp_apply,hu,map_zero,mul_zero])
    refine .inr ?_
    rw [Function.comp_apply,ho.mul _ _ (inv_ne_zero hz') ((map_ne_zero f).mpr hu),
      ho.inv hz',hf _ hu]
    linarith [(hb i hi).resolve_left hu]
  rw [Function.comp_apply,← hz,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hz')]

theorem select (h : ParticularAlg.Chart d J s) (v : Place (polar h).k (polar h).G) :
    ∃ j, Slice.Scale (state h) v.o j := by
  let x := state h
  have bad (ho : ∀ i ∈ Slice.weights, OrdGe v.o (x i) 0) : False := by
    have hg := v.order.ge_add (v.order.ge_pow (ho 5 (by decide)) 2)
      (v.order.ge_pow (ho 12 (by decide)) 2)
    rw [show x 5^2+x 12^2 = (polar h).G from state_norm h] at hg
    have hz := hg.resolve_left (polar h).hg
    rw [v.pole] at hz
    norm_num at hz
  have hu : ∃ i ∈ Slice.weights, x i ≠ 0 := by
    by_contra! h0
    exact bad (fun i hi => .inl (h0 i hi))
  obtain ⟨i,hi,hu⟩ := hu
  obtain ⟨r,hr,hn,hb⟩ := Slice.choose v.o (Slice.weights.map x)
    (List.mem_map_of_mem hi) hu
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  have hb' (i) (hi : i ∈ Slice.weights) := hb (x i) (List.mem_map_of_mem hi)
  have hl : v.o (x j) < 0 := lt_of_not_ge fun hg => bad (fun i hi => (hb' i hi).mono hg)
  exact ⟨j,hj,hn,hl,hb',weight_two hl hb'⟩

end

end QS.Conic20
