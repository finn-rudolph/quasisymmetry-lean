module

public import QS.Proofs.CoreZeroGainStreams
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! The harmonic reductions of the strain terms. Selecting slots
2 and 3 keeps the real columns out of these relations. -/

@[expose] public section

namespace QS.CoreZero.Orbit

open Set Filter Topology Asymptotics Background CoreVariation
open scoped ContDiff

noncomputable section

namespace Run

variable {r : Run} {j m : ℕ}

structure Tested (r : Run) (j : ℕ) : Prop where
  high : 5 ≤ j
  harmonic : r.Harm r.phi j
  high_row : (r.localShear*r.input j) =O[sweep] r.I j

namespace Tested

theorem u (h : r.Tested j) (e : m ≤ j) : (r.A*r.u' j m) =O[sweep] r.I j := by
  let t := fun i => r.A*r.u' j i
  have a := h.high
  have k : weight (t 2) (t 3) =O[sweep] r.I j := by
    have p := r.small_column (by omega : 3 ≤ j) h.high_row
    rw [show weight (t 2) (t 3) = r.A*r.pairU j by
      funext v
      change |r.A v*r.u' j 2 v|+|r.A v*r.u' j 3 v| = r.A v*(|r.u' j 2 v|+|r.u' j 3 v|)
      rw [abs_mul,abs_mul,abs_of_nonneg (r.pA v),mul_add]
      ]
    exact p
  have g (i) (l : i+2 ≤ j) : (t i+t (i+2)) =O[sweep] r.I j := by
    unfold t
    rw [← mul_add]
    exact times (h.harmonic i l) r.bA
  exact from_trace t (g 0 (by omega)) (fun _ p q =>
    recover_pair t k (fun i _ => g i) (by omega) p q) (by omega) e

theorem z (h : r.Tested j) (l : 1 ≤ m) (e : m ≤ j) :
    (r.A*r.z' j m) =O[sweep] r.I j := by
  obtain _|m := m
  · omega
  have s := times (r.divU_top e) r.bA
  rw [mul_add,mul_left_comm r.A (r.here r.c)] at s
  exact cancel_cost r.force_unit (remove_cost (h.u (by omega)) s)

end Tested

theorem strain_small {v : ℕ → Sig} (p : (r.A*v m) =O[sweep] r.I j)
    (k : (r.A*v (m+1)) =O[sweep] r.I j)
    (b : v m =O[sweep] (1:Sig)) (d : v (m+1) =O[sweep] (1:Sig)) :
    r.strain v m =O[sweep] r.I j := by
  have t (w : Sig) (x : (r.A*w) =O[sweep] r.I j) (y : w =O[sweep] (1:Sig)) :
      (sizeC r.localShear*w) =O[sweep] r.I j := by
    have z : ((sizeC r.localShear-r.A)*w) =O[sweep] r.I j := by
      apply times' _ y
      have m : (sizeC r.localShear-r.A) =O[sweep] sizeC (r.localShear-r.lambda) := by
        apply smaller
        intro v
        have h : r.A v = ‖r.lambda v‖ := by
          change ‖shear _ (r.sample v.1 0)‖ = _
          rw [r.at_zero]; rfl
        rw [Pi.sub_apply,h]
        exact abs_norm_sub_norm_le _ _
      exact m.trans (IsBigO.norm_left (r.lambda_move _))
    rw [sub_mul] at z
    exact parts z x
  have s : r.ar =O[sweep] sizeC r.localShear := by
    have h := re_cost r.localShear
    have q : re r.localShear = r.ar := by funext x; rw [r.shear_pack]; simp [re,pack]
    rwa [q] at h
  have a : r.ai =O[sweep] sizeC r.localShear := by
    have h := im_cost r.localShear
    have q : im r.localShear = r.ai := by funext x; rw [r.shear_pack]; simp [im,pack]
    rwa [q] at h
  exact ((prod s (isBigO_refl _ _)).trans (t _ p b)).add
    ((prod a (isBigO_refl _ _)).trans (t _ k d))

theorem Tested.su (h : r.Tested j) (e : m+1 ≤ j) :
    r.strain (r.u' j) m =O[sweep] r.I j :=
  strain_small (h.u (by omega)) (h.u e)
    ((r.ordU.at_top (j := j) (by omega)).trans (r.bJ _)) ((r.ordU.at_top e).trans (r.bJ _))

theorem Tested.sz (h : r.Tested j) (l : 1 ≤ m) (e : m+1 ≤ j) :
    r.strain (r.z' j) m =O[sweep] r.I j :=
  strain_small (h.z l (by omega)) (h.z (by omega) e)
    ((r.ordZ.at_top (j := j) (by omega)).trans (r.bJ _)) ((r.ordZ.at_top e).trans (r.bJ _))

theorem Tested.sd (h : r.Tested j) (l : 1 ≤ m) (e : m+1 ≤ j) :
    Modulo (r.I j) (r.strain (r.d' j) m) (r.C*r.strain (r.v' j) m) := by
  have a := (r.du_top (j := j) (m := m) (by omega)).mul r.boundedAr
  have b := (r.du_top e).mul r.boundedAi
  have k := times (h.su e) (r.here_bound r.sA₁)
  have v := times (h.sz l e) (r.here_bound r.sA₂)
  refine (a.add b).trans ?_
  unfold Modulo
  exact (Modulo.of_eq (by unfold strain C u' z' v'; ring)).merge (over_sum k v)

end Run

end
end QS.CoreZero.Orbit
