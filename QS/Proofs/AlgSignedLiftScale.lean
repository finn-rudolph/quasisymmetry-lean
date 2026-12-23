module

public import QS.Proofs.AlgSignedLiftBands
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Scale a monomial without dividing by the norm on the horizon.
The squared curvature and paired-jet factors are extracted only after
the full row has been collected. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Signed.NRow

open Cert

noncomputable section

/-- The two sign factors are 1 for the ordinary slots. In the paired
slots the factors are 1+t and 1-t, including for differentiated jets. -/
def Scaled (c k U V : Germ) (z a : ℕ → Germ) : Prop :=
  ∀ i, c^cost i * z i = (if i = 0 then c*k else 1) * (if i = 1 then k⁻¹ else 1) *
    U^leftSlot i * V^rightSlot i * a i

private theorem product (x y : ℕ → Germ) (m : ℕ) :
    mono (fun i => x i*y i) m = mono x m * mono y m := by
  simp only [mono,mul_pow,Finset.prod_mul_distrib]

private theorem atSlot (x : Germ) (j m : ℕ) :
    mono (fun i => if i = j then x else 1) m = x^digit m j := by
  rw [mono_eq_prod _ (le_max_left m (j+1)),
    Finset.prod_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp
  intro i _ h
  simp [h]

private theorem weighted (x : Germ) (m : ℕ) (w : ℕ → ℕ) (hw : ∀ i, 19 ≤ i → w i = 0) :
    mono (fun i => x^w i) m = x^Weight.total w m 19 := by
  have he (n : ℕ) : (∏ i ∈ Finset.range n, (x^w i)^digit m i) = x^Weight.total w m n := by
    induction n with
    | zero => simp [Weight.total]
    | succ n ih =>
      rw [Finset.prod_range_succ,ih]
      change _ = x^(Weight.total w m n + w n * digit m n)
      rw [pow_add,pow_mul]
  rw [mono_eq_prod _ (le_max_left m 19),← he]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 19))
  intro i _ hi
  simp [hw i (by simpa using hi)]

theorem Scaled.monomial {c k U V : Germ} {z a : ℕ → Germ}
    (h : Scaled c k U V z a) (m : ℕ) :
    c^degree m * mono z m =
      (c*k)^digit m 0 * (k⁻¹)^digit m 1 * U^plusCount m * V^minusCount m * mono a m := by
  have he := congrArg (fun f => mono f m) (funext h)
  rw [product,product,product,product,product,atSlot,atSlot,
    weighted c m cost (by
      intro i hi
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [add_comm]; rfl),
    weighted U m leftSlot (by intro i hi; simp [leftSlot,show ¬i < 12 by omega]),
    weighted V m rightSlot (by intro i hi; simp [rightSlot,show ¬i < 19 by omega])] at he
  exact he

section Evaluation

variable {A : Type} [CommRing A]

/-- The weight left after taking ℓYc⁵. In the middle branch use one
positive k² to cancel ℓ. In the first branch use a matched jet pair
to supply 1-t². -/
def scale (pair : Bool) (c l y t : A) (m : ℕ) :=
  l^(digit m 1/2) *
    if pair then c^(7-degree m) * (1+t)^(plusCount m-1) * (1-t)^(minusCount m-1)
    else if 0 < digit m 0 then c^(7-degree m) * y * (y*(1-t^2))^(digit m 0/2-1)
    else c^(5-degree m) * l * y

def sum (pair : Bool) (c l y t : A) (a : ℕ → A) (p : CPoly) :=
  (p.map fun e => (e.1 : A) * (scale pair c l y t e.2 * mono a e.2)).sum

def value (c l y t : A) (a b : ℕ → A) :=
  sum false c l y t a ordinary + sum true c l y t b paired

theorem map_sum {B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (pair : Bool) (c l y t : A) (a : ℕ → A) (p : CPoly) :
    f (sum pair c l y t a p) =
      sum pair (f c) (f l) (f y) (f t) (fun i => f (a i)) p := by
  induction p with
  | nil => simp [sum]
  | cons e p ih =>
    simp only [sum,List.map_cons,List.sum_cons,map_add,map_mul,map_intCast] at ih ⊢
    rw [ih]
    simp only [scale,apply_ite f,map_mul,map_pow,map_one,map_add,map_sub,mono,map_prod]

theorem map_value {B F : Type} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (c l y t : A) (a b : ℕ → A) :
    f (value c l y t a b) =
      value (f c) (f l) (f y) (f t) (fun i => f (a i)) (fun i => f (b i)) := by
  rw [value,map_add,map_sum,map_sum]; rfl

end Evaluation

end

end QS.ParticularAlg.Fast.Branch.Signed.NRow
