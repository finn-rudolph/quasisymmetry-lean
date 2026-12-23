module

public import QS.Statements.RankOneDisk_witness
import QS.Proofs.RankOneDisk
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! The free cubic in `RankOneDisk` is tested before imposing the minimum or any curl rows. -/

namespace QS.RankOneDiskWitness

open RankOne

private noncomputable def trial : RankOne.Data where
  c := ⟨1, 0, 0, 0, 0, 1, fun _ _ => 0, 1 / 2, 0, 0, 0⟩
  k := fun _ => 1
  τ := fun _ => 0
  s := fun _ => 1
  f := fun _ _ => 0

public theorem free :
    ∃ d : RankOne.Data, d.RegularOn Set.univ ∧ d.RiccatiOn Set.univ ∧
      d.c.b = 0 ∧ d.c.h = 1 ∧ d.c.I = 1 / 2 ∧ d.c.d₃ = 0 ∧ d.c.e = 0 ∧ d.c.j = 1 ∧
      (∀ m : ℕ, 2 ≤ m → m ≤ 4 → d.f m = 0) ∧
      ∀ l : ℝ, d.k l = 1 ∧ d.τ l = 0 ∧ d.s l = 1 ∧ d.row 2 1 l = 2 := by
  have reg : trial.RegularOn Set.univ :=
    ⟨isOpen_univ, fun _ _ => one_pos, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      fun _ _ _ _ => contDiffOn_const⟩
  have ric : trial.RiccatiOn Set.univ := by
    intro l _
    norm_num [trial, Data.K]
  refine ⟨trial, reg, ric, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl,
    fun l => ⟨rfl, rfl, rfl, ?_⟩⟩
  rw [(RankOneDisk.proof.2 trial _ reg ric).recentered rfl l (Set.mem_univ l)]
  have energy : trial.energy = fun _ => (1 / 2 : ℝ) := by
    funext t
    norm_num [Data.energy, Data.L₀, Data.K, trial]
  rw [energy, deriv_const]
  norm_num [trial, Data.K]

end QS.RankOneDiskWitness
