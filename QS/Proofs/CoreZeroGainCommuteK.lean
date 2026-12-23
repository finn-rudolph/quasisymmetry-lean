module

public import QS.Proofs.CoreZeroGainDamped
public import QS.Proofs.CoreZeroGainDecompose
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Commuting K through arbitrary transverse slots at the fixed fit. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {f g : Field} {A : Sig} {l : List VF} {j m : ℕ}

theorem Below.comm_step (h : r.Below A (j+1) f) (s : r.Sm g)
    (b : r.Jet A (j+1) (Orbit.act r.b.K f-g)) {X} (k : r.Good A X) :
    r.Jet A j (Orbit.act r.b.K (Orbit.act X f)-Orbit.act X g) := by
  have t := h.act (r.fixed_sm (r.frame.sBracket r.frame.sK k.sm)) k.small
  refine ((b.act k.sm).add t).eq ((smAct r.frame.sK (smAct k.sm h.sm)).sub
    (smAct k.sm s)) ?_
  intro z hz x hx
  have a := r.section_sm h.sm hz
  have e := r.frame.commute r.frame.sK k.sm a hx
  have u := r.frame.d_sub X (r.frame.dir a r.frame.sK) (r.section_sm s hz) hx
  change D X (D r.frame.b.K (f z) - g z) x + D (bracket r.frame.b.K X) (f z) x =
    D r.frame.b.K (D X (f z)) x - D X (g z) x
  rw [u,← e]
  ring

theorem Below.comm (h : r.Below A l.length f) (s : r.Sm g)
    (b : r.Jet A l.length (Orbit.act r.b.K f-g)) (k : ∀ X ∈ l, r.Good A X) :
    Modulo A (r.val (Orbit.act r.b.K (word l f))) (r.test l g) := by
  induction l generalizing f g with
  | nil => exact b.base
  | cons X l ih =>
    have d := k X (List.mem_cons_self ..)
    exact ih (h.next d.sm) (smAct d.sm s) (h.comm_step s b d)
      fun Y e => k Y (List.mem_cons_of_mem _ e)

theorem jet_zero (r : Run) (a : Sig) (n : ℕ) : r.Jet a n 0 := by
  induction n with
  | zero => exact Jet.start contDiffOn_const (isBigO_zero _ _)
  | succ n ih =>
    refine Jet.of_step contDiffOn_const (isBigO_zero _ _) fun i =>
      ih.eq (r.sm_diff (f := 0) contDiffOn_const i) ?_
    intro z _ x _
    simp [diff,pd]

theorem through (h : r.Order 0 f) (e : m ≤ j) :
    Modulo (r.damp j) (r.val (Orbit.act r.b.K (word (r.indices j m) f)))
      (r.top (Orbit.act r.b.K f) j m) := by
  refine Below.comm (g := act r.b.K f) ?_ (smAct r.frame.sK h.sm) ?_ ?_
  · rw [r.index_length e]
    exact (h.below j).scale (r.I_damp _)
  · rw [sub_self]
    exact r.jet_zero _ _
  intro X hx
  have a : r.Good (seq (r.mass 4)) X := by
    rcases List.mem_append.mp hx with hx|hx
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact r.goodL le_rfl
    · obtain ⟨_,rfl⟩ := List.mem_replicate.mp hx
      exact r.goodN le_rfl
  exact ⟨a.sm,fun i => (a.small i).scale ((r.M_I j).trans (r.I_damp _))⟩

def rate (r : Run) (f : Field) (j) := r.val (Orbit.act r.b.K (word (r.indices j 0) f)) +
  r.val (Orbit.act r.b.K (word (r.indices j 2) f))

theorem rate_eq (s : r.Sm f) (j) :
    r.rate f j =ᶠ[sweep] prime (fun i => r.tr (f (r.z i)) j ∘ r.sample i) := by
  rw [rate,r.slot_eq,r.slot_eq]
  apply Cylinder.whole_period.mpr
  refine Eventually.of_forall fun i t ht => ?_
  have h := r.section_sm s (r.base i)
  exact (r.frame.d_add r.b.K (r.slot_sm h j 0) (r.slot_sm h j 2) (r.point i ht)).symm.trans
    (r.vel (r.tr_sm h j) i ht).deriv.symm

theorem rate_E (r : Run) (j) :
    prime (r.E j) =ᶠ[sweep] r.rate r.psi j := (rate_eq r.ordZ.sm j).symm

theorem rate_F (r : Run) (j) :
    prime (r.F j) =ᶠ[sweep] r.Q*r.rate r.eta j := by
  filter_upwards [rate_eq r.ordW.sm j,(Cylinder.whole_period
    (p := fun v => v.2 ∈ time)).mpr (Eventually.of_forall fun _ _ h => h)] with v hv ht
  rw [Pi.mul_apply,hv]
  have h := r.vel (r.tr_sm (r.sw v.1) j) v.1 ht
  exact (h.differentiableAt.hasDerivAt.const_mul (r.q (r.z v.1))).deriv

end Run

end
end QS.CoreZero.Orbit
