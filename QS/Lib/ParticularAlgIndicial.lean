module

public import QS.Lib.ParticularAlgSpecialize
import Mathlib.Tactic.Ring

/-! The indicial matrix of the fast calculation with the logarithmic
derivation retained. Recover all orders above four by induction. -/

@[expose] public section

namespace QS.ParticularAlg.Fast

open LaurentSeries HahnSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {L : Derivation ℂ F F} {a : F} {r : ℤ}

def shift (L : Derivation ℂ F F) (r : ℤ) (a : F) := (r:F)*a + L a

def Ends (L : Derivation ℂ F F) (a : F) : Prop := ∃ m : ℕ, L^[m] a = 0

theorem shift_diff (L : Derivation ℂ F F) (r : ℤ) (a : F) :
    L (shift L r a) = shift L r (L a) := by
  rw [shift, shift, map_add, L.leibniz, L.map_intCast, smul_zero, add_zero, smul_eq_mul]

theorem Ends.shifted (h : Ends L a) (r : ℤ) : Ends L (shift L r a) := by
  obtain ⟨m,hm⟩ := h
  refine ⟨m, ?_⟩
  suffices L^[m] (shift L r a) = shift L r (L^[m] a) by rw [this, hm]; simp [shift]
  clear hm
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, shift_diff, Function.iterate_succ_apply']

variable {K : IntermediateField ℂ F}

theorem unshift (hl : ∀ a ∈ K, L a = 0) (h : Ends L a) (hr : r ≠ 0)
    (hs : shift L r a ∈ K) : a ∈ K := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ F).injective
  have hz := hl _ hs
  rw [shift_diff] at hz
  obtain ⟨m, hm⟩ := h
  have ha := nil_cancel L hr hz (m := m) (by
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', hm, map_zero])
  rw [shift, ha, add_zero] at hs
  have he : (r:F) ≠ 0 := Int.cast_ne_zero.mpr hr
  simpa only [mul_div_cancel_left₀ _ he] using div_mem hs (intCast_mem K r)

/-- Input polynomials at a single order are evaluated with
r+L in place of r. The first two rows have been multiplied by
−1 and 3/8 respectively. -/
def Indicial (L : Derivation ℂ F F) (K : IntermediateField ℂ F) (r : ℤ) (x v u : F) : Prop :=
  shift L (r-1) x ∈ K ∧
  shift L (r-1) (shift L (r-1) x) + shift L (r-1) (shift L (r-2) v) ∈ K ∧
  shift L (r-1) (shift L (r-3) (shift L (r-4) u)) ∈ K

theorem recover {x v u : F} (hl : ∀ a ∈ K, L a = 0)
    (hx : Ends L x) (hv : Ends L v) (hu : Ends L u)
    (hr : 4 < r) (h : Indicial L K r x v u) : x ∈ K ∧ v ∈ K ∧ u ∈ K := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  have hs : shift L (r-1) (shift L (r-1) x) ∈ K := by
    rw [shift, hl _ h₁, add_zero]
    exact mul_mem (intCast_mem _ _) h₁
  have h₄ : shift L (r-1) (shift L (r-2) v) ∈ K := by
    simpa using sub_mem h₂ hs
  refine ⟨unshift hl hx (by omega) h₁, unshift (r := r-2) hl hv (by omega) ?_,
    unshift (r := r-4) hl hu (by omega) ?_⟩
  · exact unshift hl (hv.shifted _) (by omega) h₄
  · exact unshift hl (hu.shifted _) (by omega)
      (unshift hl ((hu.shifted _).shifted _) (by omega) h₃)

def Slots (K : IntermediateField ℂ F) (X V U : F⸨X⸩) (i : ℤ) : Prop :=
  X.coeff i ∈ K ∧ V.coeff i ∈ K ∧ U.coeff i ∈ K

/-- The precise recurrence needed after the two fast comparisons.
No bound on all logarithmic degrees at once is assumed. -/
structure Recurrence (L : Derivation ℂ F F) (X V U : F⸨X⸩) : Prop where
  nil : ∀ r : ℤ, 4 < r → Ends L (X.coeff r) ∧ Ends L (V.coeff r) ∧ Ends L (U.coeff r)
  low : ∀ K : IntermediateField ℂ F, (∀ a ∈ K, L a = 0) →
    U.coeff 3 ∈ K → U.coeff 4 ∈ K → ∀ r : ℤ, r ≤ 4 → Slots K X V U r
  high : ∀ K : IntermediateField ℂ F, (∀ a ∈ K, L a = 0) →
    ∀ r : ℤ, 4 < r → (∀ i, i < r → Slots K X V U i) →
    Indicial L K r (X.coeff r) (V.coeff r) (U.coeff r)

theorem Recurrence.all {X V U : F⸨X⸩} (h : Recurrence L X V U)
    (hl : ∀ a ∈ K, L a = 0) (hr : U.coeff 3 ∈ K) (hh : U.coeff 4 ∈ K) :
    ∀ i, Slots K X V U i := by
  suffices t : ∀ m : ℕ, ∀ i : ℤ, i ≤ 4+(m:ℤ) → Slots K X V U i from
    fun i => t i.toNat i (by omega)
  intro m
  induction m with
  | zero => simpa using h.low K hl hr hh
  | succ m ih =>
    intro i hi
    by_cases hj : i ≤ 4
    · exact h.low K hl hr hh i hj
    obtain ⟨ha,hb,hc⟩ := h.nil i (by omega)
    exact recover hl ha hb hc (by omega : 4 < i)
      (h.high _ hl _ (by omega) fun j hj => ih j (by omega))

end

end QS.ParticularAlg.Fast
