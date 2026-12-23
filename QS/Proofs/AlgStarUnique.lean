module

public import QS.Proofs.AlgStarField
public import QS.Lib.AlgStarVariation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Uniqueness through any prescribed order. A first difference in
the six signed coordinates has rate two or four. The pressure row
removes the remaining b variation at rate four, with pivot −16·48.
No index of the differentiated residual is used here. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.StarSeries

open PressurePlace SeriesJet PowerSeries

noncomputable section

variable {K : Type} [Field K]

def origin (d h : K) := args 0 1 0 2 (-4) 0 d h

/-- Linearization of 32 times the field. -/
theorem linear_field (d h : K) (v : ℕ → K) (i : ℕ) (hi : i < 6) :
    SeriesJet.variation (origin d h) v (velocity i) =
    args (64*v 0) (128*v 1) (16*(v 0+v 5)+128*v 2)
      (32*(4*v 1-2*v 2+4*v 3+v 4))
      (32*(v 0-8*v 1+4*v 2+2*v 4+v 5)) (64*v 5) 0 0 i := by
  interval_cases i <;>
    simp only [velocity,SeriesJet.variation,Formula.val,origin,args,spin,sc,zero_mul,mul_zero,
      add_zero,zero_add] <;> push_cast <;> ring

theorem linear_pressure (d h : K) (v : ℕ → K) (hx : v 0 = 0) (ht : v 1 = 0)
    (ha : v 2 = 0) (hs : v 4 = 0) (hy : v 5 = 0) :
    SeriesJet.variation (origin d h) v rForm = -768*v 3 := by
  simp only [rForm,SeriesJet.variation,Formula.val,origin,args,hx,ht,ha,hs,hy,zero_mul,mul_zero,
    add_zero,zero_add]
  push_cast
  ring

variable [CharZero K]

theorem first_difference (d h : K) (v : ℕ → K) (n : ℕ)
    (he : ∀ i, i < 6 → SeriesJet.variation (origin d h) v (velocity i) = 32*n*v i)
    (h₂ : n = 2 → v 0 = 0 ∧ v 5 = 0 ∧ v 4 = 0)
    (h₄ : n = 4 → v 1 = 0 ∧ v 2 = 0 ∧ SeriesJet.variation (origin d h) v rForm = 0)
    (hc : ∀ i, 6 ≤ i → v i = 0) : ∀ i, v i = 0 := by
  have E (i : ℕ) (hi : i < 6) := (linear_field d h v i hi).symm.trans (he i hi)
  have slow (u : K) (h : 64*u = 32*n*u) (e : n = 2 → u = 0) : u = 0 := by
    by_cases hn : n = 2
    · exact e hn
    have hz : (n:K)-2 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    apply mul_left_cancel₀ hz
    linear_combination -h/32
  have fast (u : K) (h : 128*u = 32*n*u) (e : n = 4 → u = 0) : u = 0 := by
    by_cases hn : n = 4
    · exact e hn
    have hz : (n:K)-4 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
    apply mul_left_cancel₀ hz
    linear_combination -h/32
  have hx := slow (v 0) (E 0 (by decide)) fun h => (h₂ h).1
  have hy := slow (v 5) (E 5 (by decide)) fun h => (h₂ h).2.1
  have ht := fast (v 1) (E 1 (by decide)) fun h => (h₄ h).1
  have ha : v 2 = 0 := by
    refine fast _ ?_ fun h => (h₄ h).2.1
    have e := E 2 (by decide)
    simp only [args,hx,hy,add_zero,mul_zero,zero_add] at e
    exact e
  have hs : v 4 = 0 := by
    refine slow _ ?_ fun h => (h₂ h).2.2
    have e := E 4 (by decide)
    simp only [args,hx,hy,ht,ha] at e
    linear_combination e
  have hb : v 3 = 0 := by
    refine fast _ ?_ ?_
    · have e := E 3 (by decide)
      simp only [args,ht,ha,hs] at e
      linear_combination e
    intro hn
    have e := (h₄ hn).2.2
    rw [linear_pressure d h v hx ht ha hs hy] at e
    linear_combination -e/768
  intro i
  by_cases hi : 6 ≤ i
  · exact hc _ hi
  interval_cases i <;> assumption

omit [CharZero K] in
theorem Input.Center.at_origin {p : Input K} (g : p.Center) :
    ∀ i, coeff 0 (p.state i) = origin p.d p.h i := by
  intro i
  by_cases hi : i < 7
  · interval_cases i <;>
      simp only [state,args,origin,g.x,g.t,g.a,g.b,g.s,g.y,coeff_C,ite_true]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hi)
  have he : 7 + i = i+7 := Nat.add_comm _ _
  rw [he]
  exact (coeff_C (R := K) 0 p.h).trans (ite_eq_left rfl)

/-- Data needed to determine all six series through index 22. -/
structure Taylor (p : Input K) (z : ℕ → PowerSeries K) : Prop where
  center : ∀ i, coeff 0 (z i) = origin p.d p.h i
  constants : ∀ i, 6 ≤ i → z i = p.state i
  field : ∀ i, i < 6 → ∀ n < 23, coeff n ((velocity i).val z) = 32*n*coeff n (z i)
  slots₂ : coeff 2 (z 0) = p.slots.x ∧ coeff 2 (z 5) = p.slots.y ∧ coeff 2 (z 4) = p.slots.b
  slots₄ : coeff 4 (z 1) = p.slots.v ∧ coeff 4 (z 2) = p.slots.a
  pivot : coeff 4 (rForm.val z) = 0

theorem Taylor.unique {p : Input K} {z z' : ℕ → PowerSeries K}
    (a : Taylor p z) (b : Taylor p z') : ∀ i, Same 23 (z i) (z' i) := by
  suffices ∀ n < 23, ∀ i, coeff n (z i) = coeff n (z' i) from fun i n hn => this n hn i
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let v := fun i => coeff n (z i) - coeff n (z' i)
    have hs : ∀ i, Same n (z i) (z' i) := fun i j hj => ih _ hj (hj.trans hn) i
    have e := val_variation (v := v) a.center b.center hs (fun _ => rfl)
    suffices ∀ i, v i = 0 from fun i => sub_eq_zero.mp (this i)
    refine first_difference p.d p.h v n ?_ ?_ ?_ ?_
    · intro i hi
      rw [← e,a.field _ hi _ hn,b.field _ hi _ hn,← mul_sub]
    · intro h
      simp only [v,h,a.slots₂.1,b.slots₂.1,a.slots₂.2.1,b.slots₂.2.1,a.slots₂.2.2,b.slots₂.2.2,
        sub_self,and_self]
    · intro h
      rw [← e,h,a.pivot,b.pivot,sub_self]
      simp only [v,h,a.slots₄.1,b.slots₄.1,a.slots₄.2,b.slots₄.2,sub_self,and_self]
    intro i hi
    simp only [v,a.constants _ hi,b.constants _ hi,sub_self]

end

end QS.ParticularAlg.Fast.Branch.Signed.StarSeries
