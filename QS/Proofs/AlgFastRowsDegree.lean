module

public import QS.Proofs.ParticularAlgVariation
import Mathlib.Tactic.Ring

/-! The two remaining spin slots cost three orders each. Work with
evaluated polynomials throughout, allowing relations between R and H. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {R H x y : F} {i j : ℤ}

def Scalar (x : F) : Prop := ∃ c : ℂ, algebraMap ℂ F c = x

/-- Polynomial degree at most i/3, with negative bounds denoting zero. -/
inductive Deg (R H : F) : ℤ → F → Prop
  | zero (i : ℤ) : Deg R H i 0
  | scalar {i : ℤ} (hi : 0 ≤ i) (c : ℂ) : Deg R H i (algebraMap ℂ F c)
  | add {i : ℤ} {a b : F} : Deg R H i a → Deg R H i b → Deg R H i (a+b)
  | r {i : ℤ} {a : F} : Deg R H i a → Deg R H (i+3) (R*a)
  | h {i : ℤ} {a : F} : Deg R H i a → Deg R H (i+3) (H*a)

namespace Deg

theorem mono (h : Deg R H i x) (le : i ≤ j) : Deg R H j x := by
  induction h generalizing j with
  | zero => exact .zero _
  | scalar hi c => exact .scalar (hi.trans le) c
  | add _ _ ih jh => exact .add (ih le) (jh le)
  | r _ ih =>
    rw [← sub_add_cancel j 3]
    exact .r (ih (by omega))
  | h _ ih =>
    rw [← sub_add_cancel j 3]
    exact .h (ih (by omega))

theorem eq_zero (h : Deg R H i x) (hi : i < 0) : x = 0 := by
  induction h with
  | zero => rfl
  | scalar => omega
  | add _ _ ih jh => rw [ih hi, jh hi, add_zero]
  | r _ ih | h _ ih => rw [ih (by omega), mul_zero]

theorem small (h : Deg R H i x) (hi : i < 3) : Scalar x := by
  induction h with
  | zero => exact ⟨0, map_zero _⟩
  | scalar _ c => exact ⟨c,rfl⟩
  | add _ _ ih jh =>
    obtain ⟨a,rfl⟩ := ih hi
    obtain ⟨b,rfl⟩ := jh hi
    exact ⟨a+b,map_add _ _ _⟩
  | r h _ | h h _ => exact ⟨0, by rw [map_zero, h.eq_zero (by omega), mul_zero]⟩

theorem scale (h : Deg R H i x) (c : ℂ) : Deg R H i (algebraMap ℂ F c * x) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero _
  | scalar hi a => rw [← map_mul]; exact .scalar hi _
  | add _ _ ih jh => rw [mul_add]; exact .add ih jh
  | r _ ih => rw [mul_left_comm]; exact .r ih
  | h _ ih => rw [mul_left_comm]; exact .h ih

theorem neg (h : Deg R H i x) : Deg R H i (-x) := by
  simpa using h.scale (-1)

theorem sub (h : Deg R H i x) (k : Deg R H i y) : Deg R H i (x-y) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Deg R H i x) (k : Deg R H j y) : Deg R H (i+j) (x*y) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero _
  | scalar hi c => exact (k.scale c).mono (by omega)
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | r _ ih => rw [add_right_comm, mul_assoc]; exact .r ih
  | h _ ih => rw [add_right_comm, mul_assoc]; exact .h ih

theorem one : Deg R H 0 1 := by simpa using scalar (F := F) (R := R) (H := H) le_rfl 1

theorem left : Deg R H 3 R := by simpa using (one (R := R) (H := H)).r
theorem right : Deg R H 3 H := by simpa using (one (R := R) (H := H)).h

theorem sum {ι : Type} {s : Finset ι} {f : ι → F} (h : ∀ j ∈ s, Deg R H i (f j)) :
    Deg R H i (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero _
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact .add (h a (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem times_int (h : Deg R H i x) (j : ℤ) : Deg R H i ((j:F)*x) := by
  simpa only [map_intCast] using h.scale (j:ℂ)

end Deg

/-- Differentiation of scalar polynomials lowers their degree. -/
structure Slopes (L : Derivation ℂ F F) (R H : F) : Prop where
  lr : Scalar (L R)
  lh : Scalar (L H)

variable {L : Derivation ℂ F F}

theorem Slopes.lower (s : Slopes L R H) (h : Deg R H i x) : Deg R H (i-3) (L x) := by
  induction h with
  | zero => rw [map_zero]; exact .zero _
  | scalar => rw [L.map_algebraMap]; exact .zero _
  | add _ _ ih jh => rw [map_add]; exact ih.add jh
  | r hx ih =>
    obtain ⟨c,hc⟩ := s.lr
    rw [L.leibniz, smul_eq_mul, smul_eq_mul, ← hc, mul_comm _ (algebraMap ℂ F c),
      add_sub_cancel_right]
    exact .add (ih.r.mono (by omega)) (hx.scale c)
  | h hx ih =>
    obtain ⟨c,hc⟩ := s.lh
    rw [L.leibniz, smul_eq_mul, smul_eq_mul, ← hc, mul_comm _ (algebraMap ℂ F c),
      add_sub_cancel_right]
    exact .add (ih.h.mono (by omega)) (hx.scale c)

theorem Slopes.stable (s : Slopes L R H) (h : Deg R H i x) : Deg R H i (L x) :=
  (s.lower h).mono (by omega)

theorem Slopes.unshift (s : Slopes L R H) (h : Ends L x) (hj : j ≠ 0)
    (he : Deg R H i (shift L j x)) : Deg R H i x := by
  obtain ⟨m,hm⟩ := h
  induction m generalizing x with
  | zero => rw [Function.iterate_zero_apply] at hm; rw [hm]; exact .zero _
  | succ m ih =>
    have hl := s.stable he
    rw [shift_diff] at hl
    rw [Function.iterate_succ_apply] at hm
    have hu := he.sub (ih hl hm)
    rw [shift, add_sub_cancel_right] at hu
    have ha : (j:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hj
    have hb := hu.scale (j:ℂ)⁻¹
    rw [map_inv₀, ← map_intCast (algebraMap ℂ F), inv_mul_cancel_left₀ ((map_ne_zero _).mpr ha)] at hb
    exact hb

end

end QS.ParticularAlg.Fast.Rows
