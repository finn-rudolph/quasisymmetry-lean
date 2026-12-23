module

public import QS.Proofs.TransverseGradingRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Transport the coefficient law through the chosen square root.
Pairing the two derivations avoids any assumptions on the kernel of
the original map beyond the law supplied by Center. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Grading

open QS.MomentField QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

def scaled (D : LField → LField) (a : LField) : LField → LField := fun x => D x*a

theorem scaled_deriv {D : LField → LField} (h : IsRealDeriv D) (a : LField) :
    IsRealDeriv (scaled D a) :=
  ⟨fun x y => by rw [scaled,h.add,add_mul]; rfl,
   fun x y => by simp only [scaled,h.mul]; ring,fun c => by simp [scaled,h.const]⟩

def euler (n r : ℤ) := scaled (delta (0 : Derivation ℂ ℂ ℂ))
  (algebraMap ℂ LField ((r:ℂ)/n))

theorem euler_deriv [CharZero LField] (n r : ℤ) : IsRealDeriv (euler n r) :=
  scaled_deriv (log_rule _) _

theorem euler_coeff (n r : ℤ) (x : LField) (i : ℤ) :
    (euler n r x).coeff i = ((r:ℂ)/n) * (i*x.coeff i) := by
  rw [euler,scaled,mul_comm,constant_map,coeff_single_mul,sub_zero,coeff_delta]
  simp

theorem euler_law {n r : ℤ} (hn : 0 < n) {x y : LField} :
    y = euler n r x ↔ ∀ i : ℤ, (n:ℂ)*y.coeff i = r*(i:ℂ)*x.coeff i := by
  have ne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · rintro rfl i
    rw [euler_coeff,← mul_assoc,mul_div_cancel₀ _ ne,mul_assoc]
  intro h
  ext i
  apply mul_left_cancel₀ ne
  rw [euler_coeff,← mul_assoc,mul_div_cancel₀ _ ne,← mul_assoc,h]

variable [CharZero LField]

omit [CharZero LField] in
theorem root_diff {F : Type} [Field F] [Algebra ℝ F] [CharZero F] {D : F → F} (h : IsRealDeriv D) {d u : F} (e : d*u^2 = 1) :
    D u = algebraMap ℝ F (-1/2) * D d * u^3 := by
  have t := congrArg D e
  rw [h.mul,h.sq,h.one] at t
  rw [map_div₀,map_neg,map_one,map_ofNat]
  linear_combination u/2*t - D u*e

variable {A : Subalgebra ℝ LField} {φ : A →ₐ[ℝ] LField} {u v J : LField}

theorem Pair.deriv {D E : LField → LField} (hd : IsRealDeriv D) (he : IsRealDeriv E)
    (base : ∀ a : A, ∃ h : D a ∈ A, φ ⟨_,h⟩ = E (φ a))
    (d : A) (hu : d.val*u^2 = 1) (hv : φ d*v^2 = 1)
    {x y : LField} (p : Pair φ u v x y) : Pair φ u v (D x) (E y) := by
  induction p with
  | base a =>
    obtain ⟨h,hh⟩ := base a
    rw [← hh]
    exact .base (⟨_,h⟩ : A)
  | root =>
    obtain ⟨h,hh⟩ := base d
    rw [root_diff hd hu,root_diff he hv,← hh,pow_succ,pow_two,pow_succ v,pow_two]
    exact .mul (.mul (.real _) (.base (⟨_,h⟩ : A))) (.mul (.mul .root .root) .root)
  | add _ _ h g => rw [hd.add,he.add]; exact h.add g
  | mul p q h g => rw [hd.mul,he.mul]; exact (h.mul q).add (p.mul g)

omit [CharZero LField] in
theorem Pair.constant (hj : J^2 = -1) (hJ : J ∈ A) (he : φ ⟨_,hJ⟩ = J) (c : ℂ) :
    Pair φ u v (algebraMap ℂ LField c) (algebraMap ℂ LField c) := by
  have a : Pair φ u v J J := by simpa only [he] using
    (Pair.base (φ := φ) (u := u) (v := v) (⟨J,hJ⟩ : A))
  have b : Pair φ u v QS.PressurePlace.ii QS.PressurePlace.ii := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (QS.PressurePlace.complexConst.I_sq.trans hj.symm)
      with e | e
    · rw [e]; exact a
    rw [e]; exact a.neg
  rw [← Complex.re_add_im c,map_add,map_mul,← QS.PressurePlace.mapR,← QS.PressurePlace.mapR]
  exact .add (.real _) (.mul (.real _) b)

omit [CharZero LField] in
theorem Pair.extend {B : Subalgebra ℂ LField}
    (un : ∀ x y y', Pair φ u v x y → Pair φ u v x y' → y = y')
    (hc : ∀ c : ℂ, Pair φ u v (algebraMap ℂ LField c) (algebraMap ℂ LField c))
    (h : ∀ x : B, ∃ y, Pair φ u v x.val y) :
    ∃ ρ : B →ₐ[ℂ] LField, ∀ x : B, Pair φ u v x.val (ρ x) := by
  choose f hf using h
  refine ⟨{
    toFun := f
    map_zero' := un _ _ _ (hf 0) (by simpa using hc 0)
    map_one' := un _ _ _ (hf 1) (by simpa using hc 1)
    map_add' := fun x y => un _ _ _ (hf _) ((hf x).add (hf y))
    map_mul' := fun x y => un _ _ _ (hf _) ((hf x).mul (hf y))
    commutes' := fun c => un _ _ _ (hf _) (hc c) },hf⟩

end
end QS.RankTransverse.V.Fast.Grading
