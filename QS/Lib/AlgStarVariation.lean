module

public import QS.Lib.ParticularPlaceFormula
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! First differing coefficient of a polynomial in series.
The coefficient is the ordinary linearization at the common centre.
The same argument also transports agreement of the lower jets. -/

@[expose] public section

namespace QS.PressurePlace.SeriesJet

open PowerSeries

noncomputable section

variable {K : Type} [Field K]

def variation (p v : ℕ → K) : Formula → K
  | .c _ => 0
  | .x i => v i
  | .add a b => variation p v a + variation p v b
  | .mul a b => a.val p * variation p v b + b.val p * variation p v a

def Same (n : ℕ) (f g : PowerSeries K) := ∀ i < n, coeff i f = coeff i g

theorem leading {n : ℕ} (a : PowerSeries K) {b c : PowerSeries K}
    (h : Same n b c) :
    coeff n (a*(b-c)) = coeff 0 a * (coeff n b - coeff n c) := by
  rw [coeff_mul,Finset.sum_eq_single_of_mem (0,n)
    (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add _))]
  · rw [map_sub]
  intro k hk ne
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  have lt : k.2 < n := by
    by_contra! h
    exact ne (Prod.ext (by omega) (by omega))
  rw [map_sub,h _ lt,sub_self,mul_zero]

theorem Same.mul {n : ℕ} {a b c d : PowerSeries K} (ha : Same n a b) (hc : Same n c d) :
    Same n (a*c) (b*d) := by
  intro i hi
  rw [coeff_mul,coeff_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hk
  rw [ha k.1 (by omega),hc k.2 (by omega)]

theorem Same.val {n : ℕ} {a b : ℕ → PowerSeries K} (h : ∀ i, Same n (a i) (b i))
    (e : Formula) : Same n (e.val a) (e.val b) := by
  induction e with
  | c z => exact fun _ _ => rfl
  | x i => exact h i
  | add s t hs ht =>
    intro i hi
    rw [Formula.val,Formula.val,map_add,map_add,hs i hi,ht i hi]
  | mul s t hs ht => exact hs.mul ht

theorem val_center (p : ℕ → K) {a : ℕ → PowerSeries K}
    (h : ∀ i, coeff 0 (a i) = p i) (e : Formula) : coeff 0 (e.val a) = e.val p := by
  simp only [coeff_zero_eq_constantCoeff] at h ⊢
  induction e with
  | c z => rw [Formula.val,Formula.val,map_intCast]
  | x i => exact h i
  | add s t hs ht => rw [Formula.val,Formula.val,map_add,hs,ht]
  | mul s t hs ht => rw [Formula.val,Formula.val,map_mul,hs,ht]

theorem val_variation {n : ℕ} {p v : ℕ → K} {a b : ℕ → PowerSeries K}
    (ha : ∀ i, coeff 0 (a i) = p i) (hb : ∀ i, coeff 0 (b i) = p i)
    (hs : ∀ i, Same n (a i) (b i)) (hv : ∀ i, coeff n (a i) - coeff n (b i) = v i)
    (e : Formula) :
    coeff n (e.val a) - coeff n (e.val b) = variation p v e := by
  induction e with
  | c z => rw [Formula.val,Formula.val,variation,sub_self]
  | x i => exact hv i
  | add s t is it =>
    rw [Formula.val,Formula.val,map_add,map_add,variation,← is,← it]
    ring
  | mul s t is it =>
    rw [Formula.val,Formula.val,← map_sub,show s.val a*t.val a - s.val b*t.val b =
      s.val a*(t.val a-t.val b)+t.val b*(s.val a-s.val b) by ring,map_add,
      leading _ (Same.val hs t),leading _ (Same.val hs s),val_center p ha,val_center p hb,
      is,it,variation]

end

end QS.PressurePlace.SeriesJet
