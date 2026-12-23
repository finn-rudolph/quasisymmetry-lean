module

public import QS.Proofs.FlatFrontierFixedSystem
public import QS.Proofs.FlatFrontierObservationData
import QS.Proofs.FlatFrontierModeLocal
import QS.Proofs.FlatFrontierEstimatesRules
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Fixed modes. Passage from the global quadratic error class to a budget
on the current meridian. The radius used in `FlatFrontierEstimates` is precisely the level. -/

@[expose] public section

namespace QS.FlatFixed

open Set Filter Topology FrontierStrip FlatCollar
open scoped ContDiff

structure Pays (d : FlatCollar) (δ : ℝ) (P : Budget) : Prop where
  delta : δ ∈ Ioo (0:ℝ) (1/2)
  floor : ∀ᶠ ψ in 𝓝[>] (0:ℝ), ∀ K, P ψ K → d.F ψ ^ (2 - δ) ≤ K

variable {d : FlatCollar} {δ : ℝ} {P : Budget} {n : ℤ} {f g : Field}

theorem Near.m (he : Near f g) : Near (dm f) (dm g) := by
  filter_upwards [he] with ψ he
  intro m
  exact congrArg (fun h => deriv h m) (funext he)

theorem Near.x (he : Near f g) : Near (chartX f) (chartX g) := by
  filter_upwards [he.local_eq] with ψ he
  intro m
  have ht : Tendsto (fun z : ℝ => (z,m)) (𝓝 ψ) (𝓝 (ψ,m)) :=
    continuousAt_id.prodMk_nhds continuousAt_const
  exact ((he m).comp_tendsto ht).deriv_eq

theorem Near.jet_eq (he : Near f g) (w : List Bool) : Near (jet w f) (jet w g) := by
  induction w generalizing f g with
  | nil => exact he
  | cons b w ih =>
    cases b
    · exact ih he.x
    · exact ih he.m

theorem Error.replace (hf : Error P f) (he : Near g f) : Error P g :=
  fun w => (hf w).replace (he.jet_eq w)

namespace Pays

variable (hp : Pays d δ P) (hn : n ≠ 0) {S : Set Modes} {a : Modes}
include hp hn

theorem est (hS : d.ModeBound 2 S) (ha : a ∈ S) : Est P (a n) := by
  obtain ⟨C,hC,ε,hε,h⟩ := hS.2 0 0 δ hp.delta.1 (by linarith [hp.delta.2])
    (by linarith [hp.delta.2])
  refine ⟨C,hC,?_⟩
  filter_upwards [hp.floor,Ioc_mem_nhdsGT hε.1] with ψ hf hψ
  intro K hK m
  have he := h ψ hψ a ha n hn (ψ,m) ⟨hψ.1.le,le_rfl⟩ 0 le_rfl
  rw [pow_zero,one_mul,norm_iteratedFDeriv_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hf K hK) hC.le)

omit hp in
theorem diff {q : ℝ} (hS : d.ModeBound q S) (ha : a ∈ S) {D : Field → Field}
    {v : Plane} (hd : Direction D v) :
    ∃ T : Set Modes, d.ModeBound q T ∧ ∃ b ∈ T, Near (D (a n)) (b n) := by
  obtain ⟨η,hη,hs⟩ := hS.1
  refine ⟨_, d.modeBound_diff _ _ hS v,_, ⟨a,ha,rfl⟩,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hη.1] with ψ hψ
  intro m
  exact hd.value ((hs a ha n hn (ψ,m) ⟨hψ.1.le,hψ.2⟩).differentiableAt (by simp))

theorem error (hS : d.ModeBound 2 S) (ha : a ∈ S) : Error P (a n) := by
  intro w
  induction w generalizing a S with
  | nil => exact hp.est hn hS ha
  | cons b w ih =>
    cases b
    · obtain ⟨_,hT,_,hb,he⟩ := diff hn hS ha xd
      exact (ih hT hb).replace (he.jet_eq w)
    · obtain ⟨_,hT,_,hb,he⟩ := diff hn hS ha md
      exact (ih hT hb).replace (he.jet_eq w)

theorem physical (hv : d.Valid) {u : E3 → ℝ} (hu : d.ScalarBound 2 u) :
    Error P (d.fieldMode u n) :=
  hp.error hn (hu.modes hv) rfl

end Pays

end QS.FlatFixed
