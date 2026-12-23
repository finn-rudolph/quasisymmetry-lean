module

public import QS.Proofs.AlgFastRowsRemainder
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Transfer the fast weights to all inputs, including the two
additional orders of jets used by N. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Bridge

open HahnSeries LaurentSeries Cert RowLift PressureRowModel

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ} {J : Set ℝ}
  {w : Frame d s F}


theorem shifted {f : F⸨X⸩} (h : Regular f) (h₀ : f.coeff 0 = 0)
    (h₁ : w.L (f.coeff 1) = 0) (h₂ : horizontal w → w.L (f.coeff 2) = 0) :
    Flat w (mon F (-1)*f) := by
  constructor
  · intro j hj
    rw [mon_coeff]
    rcases lt_or_ge (j- -1) 0 with he|he
    · exact h _ he
    · rw [show j- -1 = 0 by omega,h₀]
  · intro a j hj
    rw [mon_coeff]
    rcases lt_or_ge (j- -1) 0 with he|he
    · rw [h _ he,map_zero]
    · have ht : j- -1 = 0 ∨ j- -1 = 1 ∨ j- -1 = 2 := by omega
      rcases ht with e|e|e <;> rw [e]
      · rw [h₀,map_zero]
      · exact h₁
      · exact h₂ a

theorem speed (w : Frame d s F) : Flat w w.V := by
  refine ⟨w.regular.2.1,fun _ i hi => ?_⟩
  rcases lt_or_ge i 0 with he|he
  · rw [w.regular.2.1 _ he,map_zero]
  · have hh : i = 0 ∨ i = 1 := by omega
    rcases hh with rfl|rfl
    · rw [w.center.2.1,w.L.map_one_eq_zero]
    · exact w.first.2.1

theorem pjet (w : Frame d s F) (n : ℕ) :
    Flat w (mon F ((n+1:ℕ):ℤ) * w.φ (dStep^[n] ⟨_,Built.p⟩)) := by
  induction n with
  | zero =>
    rw [Function.iterate_zero_apply,w.p,← mul_assoc,← mon_add,
      show ((0+1:ℕ):ℤ) + -1 = 0 by decide,mon_zero,one_mul]
    refine Flat.add ⟨w.regular.1,?_⟩ (speed w)
    intro _ i hi
    rcases lt_or_ge i 0 with he|he
    · rw [w.regular.1 _ he,map_zero]
    · have hh : i = 0 ∨ i = 1 := by omega
      rcases hh with rfl|rfl
      · rw [w.center.1,map_zero]
      · exact w.first.1
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_state]
    exact (speed w).next ih _

theorem ujet (w : Frame d s F) (n : ℕ) :
    Flat w (mon F n * w.φ (dStep^[n] ⟨_,Built.T⟩)) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,mon_zero,one_mul,Function.iterate_zero_apply,w.T]
    exact shifted w.regular.2.2 w.center.2.2 w.first.2.2 (fun a => by rw [a.1,map_zero])
  | succ n ih =>
    rw [Function.iterate_succ_apply',step_state]
    exact (speed w).next ih _

def strengths (d : PressureData) (i : ℕ) : ℝ := d.profiles.b (47-i) (i-43)

def extended (d : PressureData) (s : ℝ) (i : ℕ) : state d s :=
  if 44 ≤ i then algebraMap ℂ _ (strengths d i:ℂ) else inputs d s i

theorem input (w : Frame d s F) (i : ℕ) :
    Flat w (mon F (charge i) * w.φ (extended d s i)) := by
  have hc (z : ℂ) : Flat w (mon F 0 * w.φ (algebraMap ℂ (state d s) z)) := by
    rw [mon_zero,one_mul,w.φ.commutes]
    exact Flat.scalar _
  unfold extended
  split
  · rename_i h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
    rw [hk,add_comm 44]
    exact hc _
  · match i with
    | 0 => rw [show charge 0 = cost 0 from rfl,scaled_inputs]; exact Flat.scalar _
    | 1 => rw [show charge 1 = cost 1 from rfl,scaled_inputs]; exact Flat.scalar _
    | 4 =>
      change Flat w (mon F 0 * w.φ ⟨_,Built.x⟩)
      rw [mon_zero,one_mul,w.x]
      exact shifted w.regular.1 w.center.1 w.first.1 (fun a => a.2)
    | 5 => exact pjet w 0
    | 6 => exact pjet w 1
    | 7 => exact pjet w 2
    | 8 => exact pjet w 3
    | 9 => exact pjet w 4
    | 10 => exact pjet w 5
    | 12 => exact ujet w 0
    | 13 => exact ujet w 1
    | 14 => exact ujet w 2
    | 15 => exact ujet w 3
    | 16 => exact ujet w 4
    | 17 => exact ujet w 5
    | 23 | 24 =>
      simp only [inputs,map_zero,mul_zero]
      simpa using Flat.int (w := w) 0
    | 11 =>
      rw [show inputs d s 11 = algebraMap ℂ _ (constants d s 11) from rfl, w.φ.commutes]
      exact (Flat.monomial (show (0 : ℤ) ≤ 7 by decide)).mul (Flat.scalar _)
    | 18 =>
      rw [show inputs d s 18 = algebraMap ℂ _ (constants d s 18) from rfl, w.φ.commutes]
      exact (Flat.monomial (show (0 : ℤ) ≤ 6 by decide)).mul (Flat.scalar _)
    | 2 | 3 | 19 | 20 | 21 | 22 | _+25 => exact hc _

theorem increase {n : ℤ} {f : F⸨X⸩} (hn : n ≤ 4) (h : Flat w (mon F n * f)) :
    Flat w (mon F 4 * f) := by
  have hb := (Flat.monomial (w := w) (sub_nonneg.mpr hn)).mul h
  rwa [← mul_assoc,← mon_add,sub_add_cancel] at hb

open PressurePlace.Face (deg degN good)

theorem term (w : Frame d s F) (m : ℕ) (hd : deg charge m ≤ 4) :
    Flat w (mon F 4 * mono (fun i => w.φ (extended d s i)) m) := by
  let z := fun i => w.φ (extended d s i)
  have he (n : ℕ) : Flat w (mon F (degN charge m n) *
      ∏ i ∈ Finset.range n, z i ^ digit m i) := by
    induction n with
    | zero =>
      rw [Finset.range_zero,Finset.prod_empty,mul_one]
      exact Flat.monomial le_rfl
    | succ n ih =>
      rw [degN,mon_add,mon_pow,Finset.prod_range_succ,mul_mul_mul_comm,← mul_pow]
      exact ih.mul ((input w n).pow _)
  have hb (n : ℕ) (hn : 19 ≤ n) : degN charge m n ≤ 4 := by
    induction n, hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      have hz : charge n = 0 := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hn
        rw [hk,add_comm 19]
        rfl
      rwa [degN,hz,zero_mul,add_zero]
  rw [mono_eq_prod _ (le_max_left m 19)]
  exact increase (hb _ (le_max_right m 19)) (he _)

theorem polynomial (w : Frame d s F) {p : CPoly} (hp : checkWeight p = true) :
    Flat w (mon F 4 * w.φ (eval (extended d s) p)) := by
  rw [map_eval]
  induction p with
  | nil => rw [eval_nil,mul_zero]; simpa using Flat.int (w := w) 0
  | cons t p ih =>
    have hh : (deg charge t.2 ≤ 4 ∧ deg PressurePlace.Face.flat t.2 ≤ 0) ∧
        checkWeight p = true := by simpa [checkWeight,good] using hp
    rw [eval_cons,mul_add,mul_left_comm]
    exact ((Flat.int _).mul (term w t.2 hh.1.1)).add (ih hh.2)

end

end QS.ParticularAlg.Fast.Rows.Bridge
