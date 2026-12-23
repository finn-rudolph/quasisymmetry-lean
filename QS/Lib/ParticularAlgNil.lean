module

public import QS.Lib.ParticularAlgIndicial

/-! Local nilpotence propagates from the scaled coordinates to all
Laurent coefficients of differential polynomials. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {L : Derivation ℂ F F} {a b : F}

namespace Ends

theorem weaken {m n : ℕ} (h : L^[m] a = 0) (hm : m ≤ n) : L^[n] a = 0 := by
  induction n, hm using Nat.le_induction with
  | base => exact h
  | succ n _ ih => rw [Function.iterate_succ_apply', ih, map_zero]

theorem add (ha : Ends L a) (hb : Ends L b) : Ends L (a+b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  have h (t : ℕ) : L^[t] (a+b) = L^[t] a + L^[t] b := by
    induction t with
    | zero => rfl
    | succ t ih => simp only [Function.iterate_succ_apply', ih, map_add]
  exact ⟨m+n, by rw [h, weaken hm (by omega : m ≤ m+n), weaken hn (by omega : n ≤ m+n), add_zero]⟩

theorem mul (ha : Ends L a) (hb : Ends L b) : Ends L (a*b) := by
  obtain ⟨m,hm⟩ := ha
  obtain ⟨n,hn⟩ := hb
  induction m generalizing a b n with
  | zero => exact ⟨0, by rw [show a = 0 from hm, zero_mul]; rfl⟩
  | succ m ih =>
    induction n generalizing b with
    | zero => exact ⟨0, by rw [show b = 0 from hn, mul_zero]; rfl⟩
    | succ n jh =>
      rw [Function.iterate_succ_apply] at hm hn
      obtain ⟨r,hr⟩ := (jh hn).add (ih hm (n+1) (show L^[n+1] b = 0 by
        rwa [Function.iterate_succ_apply]))
      exact ⟨r+1, by
        rw [Function.iterate_succ_apply, L.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
        exact hr⟩

def ring (L : Derivation ℂ F F) : Subalgebra ℂ F where
  carrier := {a | Ends L a}
  zero_mem' := ⟨0, rfl⟩
  one_mem' := ⟨1, L.map_one_eq_zero⟩
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' c := ⟨1, L.map_algebraMap c⟩

end Ends

variable {X V U : F⸨X⸩}

/-- Laurent polynomials in z, the scaled unknowns and their iterated
Euler derivatives. In this chart k² = −4/z² and D = −V Δ/z. -/
inductive Generated (L : Derivation ℂ F F) (X V U : F⸨X⸩) : F⸨X⸩ → Prop
  | unit (i : ℤ) : Generated L X V U (single i 1)
  | scalar (c : ℂ) : Generated L X V U (algebraMap ℂ F⸨X⸩ c)
  | tilt : Generated L X V U X
  | speed : Generated L X V U V
  | normal : Generated L X V U U
  | add {f g} : Generated L X V U f → Generated L X V U g → Generated L X V U (f+g)
  | mul {f g} : Generated L X V U f → Generated L X V U g → Generated L X V U (f*g)
  | diff {f} : Generated L X V U f → Generated L X V U (delta L f)

variable {f : F⸨X⸩}

theorem Generated.over {B : Subalgebra ℂ F} (h : Generated L X V U f)
    (hl : ∀ a ∈ B, L a ∈ B) (hx : Over B X) (hv : Over B V) (hu : Over B U) : Over B f := by
  induction h with
  | unit i =>
    intro j
    rw [coeff_single]
    split
    · exact one_mem _
    · exact zero_mem _
  | scalar c => exact Over.lift c
  | tilt => exact hx
  | speed => exact hv
  | normal => exact hu
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | diff _ ih =>
    intro i
    rw [coeff_delta]
    exact add_mem (mul_mem (intCast_mem _ _) (ih i)) (hl _ (ih i))

theorem Generated.nil (h : Generated L X V U f)
    (ha : ∀ i, Ends L (X.coeff i) ∧ Ends L (V.coeff i) ∧ Ends L (U.coeff i)) :
    ∀ i, Ends L (f.coeff i) := by
  have hd (a : F) (h : a ∈ Ends.ring L) : L a ∈ Ends.ring L := by
    obtain ⟨m,hm⟩ := h
    exact ⟨m, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hm, map_zero]⟩
  exact h.over hd (fun i => (ha i).1) (fun i => (ha i).2.1) (fun i => (ha i).2.2)

end

end QS.ParticularAlg.Fast
