module

public import QS.Lib.IndependentClockExpansionUnique
public import QS.Lib.TaylorFieldLaurent
public import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.Ring

/-! Polynomial logarithms in each H degree. The bth root of t has
Euler weight 1/b. The eth root of H has weight (X-U)/e. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open TaylorField

noncomputable section

variable {R : Type} [CommRing R] {d : R → R}

theorem sum_rule (h : Diff d) {ι : Type} (s : Finset ι) (x y : ι → R) :
    d (∑ i ∈ s, x i*y i) = (∑ i ∈ s, d (x i)*y i) + ∑ i ∈ s, x i*d (y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,Finset.sum_insert hi,h.add,h.mul,ih]
    simp only [RingHom.id_apply]
    ring

def psD (d : R → R) (x : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun i => d (PowerSeries.coeff i x)

theorem read_psD (x : PowerSeries R) (i : ℕ) :
    PowerSeries.coeff i (psD d x) = d (PowerSeries.coeff i x) := PowerSeries.coeff_mk _ _

theorem ps_rule (h : Diff d) : Diff (psD d) := by
  constructor
  · intro x y
    ext i
    rw [map_add,read_psD,read_psD,read_psD,map_add,h.add]
  intro x y
  ext i
  simp only [RingHom.id_apply,read_psD,map_add,PowerSeries.coeff_mul]
  exact sum_rule h (Finset.HasAntidiagonal.antidiagonal i) (fun j => PowerSeries.coeff j.1 x) (fun j => PowerSeries.coeff j.2 y)

open Polynomial in
def poly (v : ℕ → R) (n : ℕ) : Polynomial R :=
  ∑ i ∈ Finset.range n, monomial i (v i)

open Polynomial in
theorem read_poly (v : ℕ → R) (n : ℕ) (h : ∀ i ≥ n, v i = 0) (i : ℕ) :
    (poly v n).coeff i = v i := by
  rw [poly,finsetSum_coeff,Finset.sum_eq_single i,coeff_monomial,Finsupp.single_eq_same]
  · intro j _ hj
    rw [coeff_monomial,Finsupp.single_eq_of_ne hj.symm]
  intro hi
  rw [coeff_monomial,h i (by simpa using hi)]
  simp

def polyD (d : R → R) (x : Polynomial R) := poly (fun i => d (x.coeff i)) (x.natDegree+1)

theorem read_polyD (h : Diff d) (x : Polynomial R) (i : ℕ) :
    (polyD d x).coeff i = d (x.coeff i) :=
  read_poly _ _ (by intro j hj; rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj,h.zero]) i

theorem poly_rule (h : Diff d) : Diff (polyD d) := by
  constructor
  · intro x y
    ext i
    rw [Polynomial.coeff_add,read_polyD h,read_polyD h,read_polyD h,Polynomial.coeff_add,h.add]
  intro x y
  ext i
  simp only [RingHom.id_apply,Polynomial.coeff_add,Polynomial.coeff_mul,read_polyD h]
  exact sum_rule h (Finset.HasAntidiagonal.antidiagonal i) (fun j => x.coeff j.1) (fun j => y.coeff j.2)

variable {M : Type} [Field M]

abbrev Logs (M : Type) [Field M] := Polynomial (LaurentSeries M)
abbrev World (M : Type) [Field M] := PowerSeries (Logs M)

def clockD (b : ℕ) (x : LaurentSeries M) :=
  HahnSeries.C ((b:M)⁻¹)*euler x

theorem clock_rule (b : ℕ) : Diff (clockD (M := M) b) := by
  constructor
  · intro x y
    have ha : euler (x+y) = euler x+euler y := by
      ext n
      simp only [coeff_euler,HahnSeries.coeff_add,smul_add]
    rw [clockD,ha,mul_add]
    rfl
  intro x y
  simp only [clockD,euler_mul,RingHom.id_apply]
  ring

def delta (b : ℕ) (x : Logs M) := polyD (clockD b) x + Polynomial.derivative x

theorem delta_rule (b : ℕ) : Diff (delta (M := M) b) := by
  have h := poly_rule (clock_rule (M := M) b)
  constructor
  · intro x y
    rw [delta,h.add,map_add]
    unfold delta
    ring
  intro x y
  simp only [delta,h.mul,Polynomial.derivative_mul,RingHom.id_apply]
  ring

def weight (e : ℕ) (x : World M) :=
  PowerSeries.C (Polynomial.C (HahnSeries.C ((e:M)⁻¹))) * PowerSeries.X * PowerSeries.derivative x

def motion (e b : ℕ) (A x : World M) := psD (delta b) x + A*weight e x

theorem motion_rule (e b : ℕ) (A : World M) : Diff (motion e b A) := by
  have h := ps_rule (delta_rule (M := M) b)
  constructor
  · intro x y
    simp only [motion,h.add,weight,map_add]
    ring
  intro x y
  simp only [motion,h.mul,weight,Derivation.leibniz,smul_eq_mul,RingHom.id_apply]
  ring

end
end QS.ClockExclusion.Expansion
