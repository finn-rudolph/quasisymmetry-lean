module

public import QS.Proofs.AlgFastRowsScalarInputs
public import QS.Proofs.AlgFastRowsPressure
import Mathlib.Tactic.Ring

/-! A checked support condition certifies a scalar remainder. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F}


open RowLift

def ground (F : Type) [Field F] [Algebra ℂ F] := (⊥ : IntermediateField ℂ F)

theorem scalar_iff {a : F} : a ∈ ground F ↔ Scalar a := IntermediateField.mem_bot

def Known (w : Frame p s F) (ks : List ℕ) := ∀ i ∈ ks, point w i ∈ ground F

variable {ks : List ℕ} {a : F} {q r : Packed}

theorem Known.cons {i : ℕ} (h : Known w ks) (hi : point w i ∈ ground F) : Known w (i::ks) := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · exact hi
  · exact h _ hj

theorem Known.start (h : LowData w) : Known w profiles := by
  intro i hi
  have he : ∀ j ∈ profiles, j < 39 := by decide
  rw [point,ite_eq_left (he i hi)]
  match i with
  | 0 => exact one_mem _
  | 1 => exact scalar_iff.mpr h.tilt
  | 2 | 4 => simp [profiles] at hi
  | 7 => exact zero_mem _
  | 3 | 5 | 6 | 8 | _+9 =>
    exact scalar_iff.mpr ⟨_,rfl⟩

theorem Known.packed (h : Known w ks) (hc : suppOk ks 128 (orAll q.terms) = true) :
    val (point w) q ∈ ground F := by
  suffices ∀ f : CPoly, (∀ t ∈ f, t ∈ q.terms) → Cert.eval (point w) f ∈ ground F from
    this q.terms (fun _ ht => ht)
  intro f
  induction f with
  | nil => intro _; rw [eval_nil]; exact zero_mem _
  | cons t f ih =>
    intro he
    rw [eval_cons]
    refine add_mem (mul_mem (intCast_mem _ _) ?_) (ih (fun u hu => he u (List.mem_cons_of_mem _ hu)))
    unfold mono
    apply prod_mem
    intro i _
    by_cases hd : digit t.2 i = 0
    · rw [hd,pow_zero]; exact one_mem _
    exact pow_mem (h i (suppOk_spec hc i (ne_of_gt ((Nat.pos_of_ne_zero hd).trans_le
      (digit_le_orAll (he t List.mem_cons_self) i))))) _

theorem Known.pivot (h : Known w ks) (hq : Gives (point w) q 0)
    (hr : Gives (point w) r a) (hc : supported ks (minus q r) = true) : a ∈ ground F := by
  rw [supported,Bool.and_eq_true] at hc
  have he := h.packed (q := minus q r) hc.2
  rw [minus_val hq hr hc.1,zero_sub] at he
  exact neg_mem_iff.mp he

theorem Known.scaled {k : ℤ} (h : Known w ks) (hq : Gives (point w) q 0)
    (hr : Gives (point w) r a) (hc : supported ks (minus q (scale k r)) = true)
    (hk : k ≠ 0) : a ∈ ground F := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  simpa only [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr hk : (k:F) ≠ 0)]
    using div_mem (h.pivot hq (scaled_val k hr) hc) (intCast_mem (ground F) k)

theorem unshift_ground (h : Ends w.L a) {k : ℤ} (hk : k ≠ 0)
    (hs : shift w.L k a ∈ ground F) : a ∈ ground F := by
  refine unshift ?_ h hk hs
  intro x hx
  obtain ⟨z,rfl⟩ := scalar_iff.mp hx
  exact w.L.map_algebraMap _

end

end QS.ParticularAlg.Fast.Rows.Code.Low
