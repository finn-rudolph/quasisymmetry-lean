module

public import QS.Proofs.CoreZeroGainBudget
public import QS.Proofs.CoreZeroGainFreeze
public import QS.Proofs.CoreZeroGainRows
import QS.Proofs.CoreZeroFreeze
import QS.Proofs.CoreVariationRows
import QS.Lib.Vector3
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Smooth joint fields on the product of the curved patches. The
first argument is the parameter of the fit. All words in X and Y
act only on the second argument. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics CoreVariation Background
open scoped ContDiff

noncomputable section

abbrev Field := E3 → E3 → ℝ
abbrev Vector := E3 → E3 → E3

def fixed {E : Type} (f : E3 → E) : E3 → E3 → E := fun _ => f
def move (X : Vector) (f : Field) : Field := fun z => D (X z) (f z)
def partials (l : List (Fin 3)) (f : Field) : Field := fun z => pds l (f z)
def diff (i : Fin 3) (f : Field) : Field := fun z => pd i (f z)
def seq (u : Seq) : Cylinder.Signal := fun v => u v.1
def signal (g : ℕ → Wave) : Cylinder.Signal := fun v => g v.1 v.2

namespace Run

variable (r : Run)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev area := r.frame.patch ×ˢ r.frame.patch
abbrev Sm (f : E3 → E3 → E) := ContDiffOn ℝ ∞ (Function.uncurry f) r.area
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
def same (f g : E3 → E3 → E) := ∀ z ∈ r.frame.patch, EqOn (f z) (g z) r.frame.patch
def val (f : E3 → E3 → E) (v : Cylinder.Index) := f (r.z v.1) (r.sample v.1 v.2)
def Cost (A : Cylinder.Signal) (f : E3 → E3 → E) := r.val f =O[Cylinder.sweep] A

theorem location : ∀ᶠ v in Cylinder.sweep, (r.z v.1,r.sample v.1 v.2) ∈ r.area :=
  Cylinder.whole_period.mpr (Eventually.of_forall fun i _ ht => ⟨r.base i,r.point i ht⟩)

theorem in_compact :
    ∃ T : Set E3, IsCompact T ∧ T ⊆ r.frame.patch ∧
      ∀ᶠ i in atTop, r.b.Stays T (r.z i) := by
  have h := r.hw.restrict r.frame.op r.frame.core (show r.frame.patch ⊆ r.W from inter_subset_left)
  obtain ⟨V,T,hv,ct,sub,inc,k⟩ := h.orbit_compact
  refine ⟨T,ct,sub,?_⟩
  filter_upwards [r.frame.hc.close V hv.open_fit hv.around] with i hi
  change r.sample i 0 ∈ V at hi
  rw [r.at_zero] at hi
  exact ⟨inc hi,k _ hi⟩

theorem bounded {f : E3 → E3 → E} (s : r.Sm f) : r.Cost 1 f := by
  obtain ⟨T,ct,sub,k⟩ := r.in_compact
  obtain ⟨C,h⟩ := (ct.prod ct).exists_bound_of_continuousOn
    (s.continuousOn.mono (Set.prod_mono sub sub))
  apply IsBigO.of_bound C
  apply Cylinder.whole_period.mpr
  filter_upwards [k] with i hi t _
  rw [Pi.one_apply,norm_one,mul_one]
  exact h (r.z i,r.sample i t) ⟨hi.1,hi.2 t⟩

theorem fixed_sm {f : E3 → E} (h : r.frame.Smooth f) : r.Sm (fixed f) :=
  h.comp contDiffOn_snd (fun _ hp => hp.2)

theorem section_sm {f : E3 → E3 → E} (h : r.Sm f) {z : E3} (hz : z ∈ r.frame.patch) :
    r.frame.Smooth (f z) :=
  h.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hx => ⟨hz,hx⟩)

theorem sm_d {f : E3 → E3 → E} (h : r.Sm f) :
    r.Sm (fun z => fderiv ℝ (f z)) := by
  let J : E3 →L[ℝ] E3 × E3 := (0 : E3 →L[ℝ] E3).prod (ContinuousLinearMap.id ℝ E3)
  have op := r.frame.op.prod r.frame.op
  have d : ContDiffOn ℝ ∞ (fderiv ℝ (Function.uncurry f)) r.area :=
    h.fderiv_of_isOpen op (by simp)
  refine (d.clm_comp (contDiffOn_const (c := J))).congr ?_
  intro p hp
  ext v
  exact (Cylinder.frozen ((h.contDiffAt (op.mem_nhds hp)).differentiableAt (by simp)) v).symm

theorem sm_move {f : Field} {X : Vector} (s : r.Sm X) (h : r.Sm f) : r.Sm (move X f) :=
  (r.sm_d h).clm_apply s

theorem sm_diff {f : Field} (h : r.Sm f) (i) : r.Sm (diff i f) :=
  (r.sm_d h).clm_apply contDiffOn_const

theorem sm_coord {X : Vector} (s : r.Sm X) (i : Fin 3) :
    r.Sm (fun z x => X z x i) := contDiffOn_euclidean.mp s i

end Run
end
end QS.CoreZero.Orbit
