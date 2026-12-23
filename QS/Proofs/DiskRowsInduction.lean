module

public import QS.Proofs.DiskRowsSolve
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Physical induction through the fifth shape. The trial binormal is the pure u
coefficient of the actual displacement. Its curl vanishes and identifies the solved one. -/

@[expose] public section

namespace QS.DiskRows

open Pressure RankDisk
open scoped ContDiff

noncomputable section

variable {d : PressureData} {m : ℕ} {Y : Triple}

theorem pre_T (d : PressureData) (m : ℕ) :
    (pre d m).T = (shape d (m-1)).T - scalar (1/(m:ℝ)) *
      degreePart (Pressure.euler d (shape d (m-1))) m := rfl

theorem pre_N (d : PressureData) (m : ℕ) :
    (pre d m).N = (shape d (m-1)).N + axial (fun l => 1/(2*d.k l)) *
      degreePart (longResidual d ⟨(shape d (m-1)).N,(shape d (m-1)).L,(pre d m).T⟩) m := rfl

theorem pre_L (d : PressureData) (m : ℕ) :
    (pre d m).L = (shape d (m-1)).L - axial d.k * integralV
      (degreePart (jacResidual d ⟨(pre d m).N,(shape d (m-1)).L,(pre d m).T⟩) (m-1)) := rfl

theorem trial_matches (e : Equations d Y) (hk : ∀ l, 0 < d.k l)
    (hm : 2 ≤ m) (h5 : m ≤ 5) (hprev : Close m (shape d (m-1)) Y) :
    Close (m+1) (trial (pre d m) m (coeff Y.L m 0)) Y := by
  have h := shape_bounds d (m-2)
  rw [show m-2+1=m-1 by omega] at h
  have hp := (pre_bounds d hm).1
  have et := pre_T d m
  have en := pre_N d m
  have el := pre_L d m
  generalize pre d m = B at hp et en el ⊢
  generalize shape d (m-1) = X at h hprev et en el
  have ht : HighOrder (m+1) (Y.T - B.T) := by
    rw [et]
    exact solve_T e (by omega) h5 ((leading_center _).trans (h.1.of_le (by decide))) hprev
  have hy : Close 2 (leading d) ⟨X.N,X.L,B.T⟩ := ⟨h.1.N,h.1.L,hp.T⟩
  have hn : HighOrder (m+1) (Y.N - B.N) := by
    rw [en]
    exact solve_N e hk (by omega) h5 ((leading_center _).trans (hy.of_le (by decide)))
      ⟨hprev.N,hprev.L,ht.of_le (by omega)⟩ ht
  have hz : Close 2 (leading d) ⟨B.N,X.L,B.T⟩ := ⟨hp.N,h.1.L,hp.T⟩
  refine ⟨hn,?_,ht⟩
  change HighOrder (m+1) (Y.L - (B.L + axial (coeff Y.L m 0) * u^m))
  rw [el]
  exact solve_L e hk hm h5 hz ⟨hn.of_le (by omega),hprev.L,ht.of_le (by omega)⟩ hn ht
    (h.2 _ (by rw [degree_single_add_single]; omega))

theorem step_matches (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (hn : d.profiles.n ≠ 0)
    (hm : 2 ≤ m) (h5 : m ≤ 5) (hprev : Close m (shape d (m-1)) Y) :
    Close (m+1) (shape d m) Y := by
  have h := trial_matches e hk hm h5 hprev
  have h0 := (leading_center d).trans (((pre_bounds d hm).1.trans
    ((trial_close _ m (coeff Y.L m 0)).of_le hm)).of_le (by decide))
  have h1 := e.col h5 (by omega : 1 < m)
  rw [col_stable d h0 h (by omega)] at h1
  have hf : coeff Y.L m 0 = free d m (pre d m) := by
    funext l
    exact (var_pivot hm (hk l) hn _).mp (congrFun h1 l)
  rw [shape_eq d hm,← hf]; exact h

theorem shape_matches (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (hn : d.profiles.n ≠ 0)
    (hlin : Close 2 (leading d) Y) (hm : 1 ≤ m) (h5 : m ≤ 5) :
    Close (m+1) (shape d m) Y := by
  induction m, hm using Nat.le_induction with
  | base => rw [shape]; exact hlin
  | succ m hm ih => exact step_matches e hk hn (by omega) h5 (ih (by omega))

theorem rows (e : Equations d Y) (hk : ∀ l, 0 < d.k l) (hn : d.profiles.n ≠ 0)
    (hlin : Close 2 (leading d) Y) (hr : d.RiccatiOn Set.univ) : P6 d Set.univ := by
  have hc : ∀ m i, 1 ≤ m → m ≤ 5 → i < m → C d m i = 0 := by
    intro m i hm h5 hi
    have hs := shape_matches e hk hn hlin hm h5
    have h0 := ((leading_center d).trans (hlin.of_le (by decide))).trans
      (hs.symm.of_le (by omega))
    rw [C, ← col_stable d h0 hs hi, e.col h5 hi]
  have hq : ∀ m, 1 ≤ m → m ≤ 5 → ∀ l, Q d m l = 0 := by
    intro m hm h5 l
    rw [Q,hc m 0 hm h5 hm, Pi.zero_apply,mul_zero]
  refine ⟨⟨⟨hr,?_⟩,?_⟩,?_⟩ <;> intro l _ <;>
    simp only [hq 2 (by decide) (by decide), hq 3 (by decide) (by decide),
      hq 4 (by decide) (by decide), hq 5 (by decide) (by decide),
      hc 3 2 (by decide) (by decide) (by decide), hc 4 2 (by decide) (by decide) (by decide),
      hc 4 3 (by decide) (by decide) (by decide), hc 5 2 (by decide) (by decide) (by decide),
      hc 5 3 (by decide) (by decide) (by decide), hc 5 4 (by decide) (by decide) (by decide),
      Pi.zero_apply, and_self]

end

end QS.DiskRows
