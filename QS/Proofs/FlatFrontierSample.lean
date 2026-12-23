module

public import QS.Proofs.FlatFrontierObservationData
public import QS.Proofs.FlatFrontierSeqJet
import QS.Proofs.FlatFrontierEstimatesInterpolate
import Mathlib.Analysis.SpecificLimits.Basic

/-! Failure to gain any positive power is witnessed by a single sequence of shrinking slabs, with
frequency tending to infinity. -/

@[expose] public section

namespace QS.FrontierSeq

open Set Filter Topology FlatCollar

structure Sample (d : FlatCollar) where
  τ : ℕ → ℝ
  x : ℕ → ℝ
  m : ℕ → ℝ
  n : ℕ → ℤ
  slab : ∀ i, τ i ∈ Ioc 0 d.ε
  lev : ∀ i, x i ∈ Icc 0 (τ i)
  ne : ∀ i, n i ≠ 0
  small : Tendsto τ atTop (𝓝 0)
  large : Tendsto (fun i => |(n i : ℝ)|) atTop atTop
  pos : ∀ i, 0 < d.F (τ i)
  lim : Tendsto (fun i => d.F (τ i)) atTop (𝓝 0)

def Improves (d : FlatCollar) (f : Modes) (L : ℝ → ℝ → Prop) : Prop :=
  ∃ k : ℝ, 1 < k ∧ ∃ N : ℕ, ∃ ε ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 ε, ∀ x ∈ Icc 0 τ,
    L τ x → ∀ m : ℝ, ∀ n : ℤ, n ≠ 0 → (N : ℝ) ≤ |(n : ℝ)| → ‖f n (x,m)‖ ≤ d.F τ ^ k

variable {d : FlatCollar} {f : Modes} {L : ℝ → ℝ → Prop}

namespace Sample

variable (q : Sample d)

def scale : Scale := ⟨fun i => d.F (q.τ i),q.pos,q.lim⟩

def amp (f : Modes) (i : ℕ) := f (q.n i) (q.x i,q.m i)

def Big (f : Modes) : Prop :=
  (∀ i, q.amp f i ≠ 0) ∧ ∀ b : ℝ, 1 < b → ∀ᶠ i in atTop, q.scale.F i ^ b ≤ ‖q.amp f i‖

theorem shrink {ε : ℝ} (h : 0 < ε) : ∀ᶠ i in atTop, q.τ i ∈ Ioc 0 ε :=
  (q.small.eventually (ge_mem_nhds h)).mono fun i hi => ⟨(q.slab i).1,hi⟩

theorem levels {ε : ℝ} (h : 0 < ε) : ∀ᶠ i in atTop, q.x i ∈ Icc 0 ε :=
  (q.shrink h).mono fun i hi => ⟨(q.lev i).1,(q.lev i).2.trans hi.2⟩

theorem central : Tendsto q.x atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds q.small
    (fun i => (q.lev i).1) (fun i => (q.lev i).2)

def sub (φ : ℕ → ℕ) (hφ : StrictMono φ) : Sample d where
  τ := q.τ ∘ φ
  x := q.x ∘ φ
  m := q.m ∘ φ
  n := q.n ∘ φ
  slab i := q.slab (φ i)
  lev i := q.lev (φ i)
  ne i := q.ne (φ i)
  small := q.small.comp hφ.tendsto_atTop
  large := q.large.comp hφ.tendsto_atTop
  pos i := q.pos (φ i)
  lim := q.lim.comp hφ.tendsto_atTop

variable {q}

theorem Big.sub (h : q.Big f) (φ : ℕ → ℕ) (hφ : StrictMono φ) : (q.sub φ hφ).Big f :=
  ⟨fun _ => h.1 _,fun b hb => hφ.tendsto_atTop.eventually (h.2 b hb)⟩

theorem Big.recip (h : q.Big f) : q.scale.Ord (-1) (fun i => (q.amp f i)⁻¹) := by
  apply Scale.ord_of_bound
  intro b hb
  refine ⟨1,?_⟩
  filter_upwards [h.2 (-b) (by linarith)] with i hi
  rw [norm_inv,one_mul]
  have h0 := q.scale.pos i
  have H := inv_anti₀ (Real.rpow_pos_of_pos h0 _) hi
  rwa [Real.rpow_neg h0.le,inv_inv] at H

end Sample

theorem improves_of_test (hv : d.Valid)
    (hC : ∀ M : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ τ ∈ Ioc 0 d.ε, d.F τ ≤ C * τ ^ M)
    (hz : ∃ η ∈ Ioc 0 d.ε, ∀ τ ∈ Ioc 0 η, d.F τ = 0 → ∀ x ∈ Icc 0 τ, L τ x →
      ∀ m n, n ≠ 0 → f n (x,m) = 0)
    (h : ∀ q : Sample d, (∀ i, L (q.τ i) (q.x i)) → q.Big f → False) :
    Improves d f L := by
  by_contra hn
  unfold Improves at hn
  push Not at hn
  obtain ⟨η,hη,hz⟩ := hz
  let u : ℕ → ℝ := fun i => 1 / ((i : ℝ)+1)
  have hu : ∀ i, 0 < u i := fun i => by unfold u; positivity
  have hu' : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose τ hτ x hx hl m n hne hlarge hbad using fun i =>
    hn (1+u i) (by linarith [hu i]) i (min η (u i))
      ⟨lt_min hη.1 (hu i),(min_le_left _ _).trans hη.2⟩
  have ht (i) : τ i ∈ Ioc 0 d.ε :=
    ⟨(hτ i).1,((hτ i).2.trans (min_le_left _ _)).trans hη.2⟩
  have hp (i) : 0 < d.F (τ i) := by
    refine lt_of_le_of_ne (d.F_nonneg_of_valid hv _ (ht i)) ?_
    intro he
    have h' := hbad i
    rw [hz _ ⟨(hτ i).1,(hτ i).2.trans (min_le_left _ _)⟩ he.symm _ (hx i) (hl i) _ _ (hne i),
      norm_zero,he.symm,Real.zero_rpow (by linarith [hu i] : 1 + u i ≠ 0)] at h'
    exact lt_irrefl _ h'
  have ht0 : Tendsto τ atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hu' (fun i => (ht i).1.le) (fun i => (hτ i).2.trans (min_le_right _ _))
  obtain ⟨C,-,hC⟩ := hC 1
  have hf0 : Tendsto (fun i => d.F (τ i)) atTop (𝓝 0) := by
    have hh := ht0.const_mul C
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
      (fun i => (hp i).le) (fun i => by simpa using hC _ (ht i))
  let q : Sample d := ⟨τ,x,m,n,ht,hx,hne,ht0,
    tendsto_atTop_mono hlarge tendsto_natCast_atTop_atTop,hp,hf0⟩
  refine h q hl ⟨fun i => norm_pos_iff.mp ((Real.rpow_pos_of_pos (hp i) _).trans (hbad i)),?_⟩
  intro b hb
  filter_upwards [q.scale.le_one,hu'.eventually (ge_mem_nhds (sub_pos.mpr hb))] with i hi hu
  exact (Real.rpow_le_rpow_of_exponent_ge (q.scale.pos i) hi
    (show 1+u i ≤ b by linarith)).trans (hbad i).le

end QS.FrontierSeq
