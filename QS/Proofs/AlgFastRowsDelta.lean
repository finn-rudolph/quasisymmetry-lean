module

public import QS.Proofs.AlgFastRowsInputs
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Concrete derivation for the logarithmic jet check. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code

open HahnSeries LaurentSeries Cert ActiveClock Packed RowLift

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] (L : Derivation ℂ F F)

theorem delta_support (f : F⸨X⸩) : (delta L f).support ⊆ f.support := by
  intro i hi he
  exact (Function.mem_support.mp hi) (by rw [coeff_delta,he,
    map_zero,mul_zero,add_zero])

theorem delta_mul (f g : F⸨X⸩) :
    delta L (f*g) = f * delta L g + g * delta L f := by
  rw [mul_comm g]
  ext i
  rw [coeff_delta,coeff_add,coeff_mul,coeff_mul_right' g.isPWO_support (delta_support L g),
    coeff_mul_left' f.isPWO_support (delta_support L f),map_sum,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨j,k⟩ h
  have he : j + k = i := (Finset.mem_antidiagonal.mp h).2.2
  simp only [coeff_delta,L.leibniz,smul_eq_mul,← he,Int.cast_add]
  ring

def deltaAdd : F⸨X⸩ →+ F⸨X⸩ where
  toFun := delta L
  map_zero' := by ext i; simp [coeff_delta]
  map_add' := by intros; ext i; simp [coeff_delta]; ring

def intD {K : Type*} [CommRing K] (f : K →+ K) (hf : ∀ a b, f (a*b) = a*f b + b*f a) :
    Derivation ℤ K K := Derivation.mk' f.toIntLinearMap hf

def eulerD :=
  intD (deltaAdd L) (delta_mul L)

theorem delta_single (i : ℤ) (x : F) :
    delta L (single i x) = single i ((i:F)*x + L x) := by
  ext j
  rw [coeff_delta]
  by_cases h : j = i
  · rw [h,coeff_single_same,coeff_single_same]
  · rw [coeff_single_of_ne h,coeff_single_of_ne h,map_zero,mul_zero,add_zero]

/-- Packed.diff with a support bound covering all logarithmic derivatives. -/
def differentiate (rates : List (ℕ × ℕ)) (fixed : List ℕ) (p : Packed) : Packed :=
  let cs := rates.map fun a => (a.1, (v a.2).terms)
  let r := derivD 0 0 cs p.terms
  ⟨r,p.ok && suppOk (fixed ++ cs.map Prod.fst) 128 (orAll p.terms) &&
    checkDeriv 0 0 cs p.terms r⟩

theorem diff_val {K : Type*} [CommRing K] (x : ℕ → K) (D : Derivation ℤ K K)
    {rates : List (ℕ × ℕ)} {fixed : List ℕ} (p : Packed)
    (hr : ∀ a ∈ rates, D (x a.1) = x a.2) (hf : ∀ i ∈ fixed, D (x i) = 0) :
    Gives x (differentiate rates fixed p) (D (val x p)) := by
  intro h
  simp only [differentiate,Bool.and_eq_true] at h
  refine derivStep _ _ 128 h.2 h.1.2 x D ?_ hf
  intro c hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
  exact (var x a.2 rfl).trans (hr _ ha).symm

end

end QS.ParticularAlg.Fast.Rows.Code
