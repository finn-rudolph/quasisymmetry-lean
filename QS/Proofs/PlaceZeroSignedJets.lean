module

public import QS.Proofs.PlaceZeroSignedRegion
public import QS.Proofs.PlaceZeroSignedBase
import QS.Lib.CertSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A chart for independent initial weights and logarithmic derivatives of both jet
families. If a scaled residue is zero the entire nominal series for it is zero. -/

@[expose] public section

namespace QS.PressurePlace.SignedZero

open scoped LaurentSeries WithZero
open Face Cert Rows

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y R q t s g : F} {h : Curve F k}
  {u : ℕ → ℂ} {v : Valuation F ℤᵐ⁰} {J : ℂ}

noncomputable def values (u : ℕ → ℂ) (J X P Q D A B : ℂ) (i : ℕ) : ℂ :=
  if i < 2 then 1 else if i = 4 then X
  else if 5 ≤ i ∧ i < 12 then rise D A P (i - 5)
  else if 12 ≤ i ∧ i < 19 then rise D B Q (i - 12)
  else if i = 19 then J else if 20 ≤ i ∧ i < 25 then 0 else u i

open Formula

def model (X P Q D A B : Formula) (i : ℕ) : Formula :=
  if i < 2 then c 1 else if i = 4 then X
  else if 5 ≤ i ∧ i < 12 then jetF D A P (i - 5)
  else if 12 ≤ i ∧ i < 19 then jetF D B Q (i - 12)
  else Formula.x i

theorem model_eval (u : ℕ → ℂ) (J m d Z : ℂ) (X P Q D A B : Formula) :
    let y := args u 1 J m d Z
    (fun i => (model X P Q D A B i).val y) =
      values u J (X.val y) (P.val y) (Q.val y) (D.val y) (A.val y) (B.val y) := by
  intro y
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18
  | 19 | 20 | 21 | 22 | 23 | 24 =>
    norm_num [model, values, jetF_val, val, y, args]
  | i + 25 =>
    simp only [model, values, show ¬i + 25 < 2 by omega, show i + 25 ≠ 4 by omega,
      show ¬i + 25 < 12 by omega, show ¬i + 25 < 19 by omega, show ¬i + 25 < 25 by omega,
      show i + 25 ≠ 19 by omega, and_false, ↓reduceIte, val]
    rfl

theorem jet_chart (u : ℕ → ℂ) (J : ℂ) {D W V : F} {d e j l m n y z r I O U : ℤ}
    {X P Q a b c : ℂ}
    (nk : k ≠ 0) (ht : t ≠ 0) (hs : s ≠ 0) (hg : g ≠ 0)
    (ht' : v t < 1) (hs' : v s < 1)
    (hk : t = k)
    (hD : t ^ d * s ^ e * g ^ j = D) (hW : t ^ l * s ^ m * g ^ n = W)
    (hV : t ^ y * s ^ z * g ^ r = V) (H : Scale h v D)
    (ha : HasLimit v (D * (h.diff D / D)) (-a))
    (hb : HasLimit v (D * (h.diff W / W)) (-b))
    (hc : HasLimit v (D * (h.diff V / V)) (-c))
    (hx : HasLimit v (t ^ I * s ^ O * g ^ U * x) X)
    (hp : HasLimit v (W * R) P) (hY : HasLimit v (V * q) Q) :
    Chart v t s (wt (-1) I d l y) (wt 0 O e m z)
      (shift g (wt 0 U j n r) (inputs h u J x R q)) (values u J X P Q a b c) := by
  subst t
  have ip := jet3 nk hs hg hD hW H ha hb hp
  have iy := jet3 nk hs hg hD hV H ha hc hY
  refine ⟨H.place, nk, hs, ht', hs', fun idx => ?_⟩
  match idx with
  | 0 | 1 | 2 | 3 =>
    simp [inputs, putSign, shift, wt, cap, jet, values, nk, HasLimit]
  | 4 => simp only [mul_assoc] at hx; exact hx
  | 5 => exact ip 0
  | 6 => exact ip 1
  | 7 => exact ip 2
  | 8 => exact ip 3
  | 9 => exact ip 4
  | 10 => exact ip 5
  | 11 => exact ip 6
  | 12 => exact iy 0
  | 13 => exact iy 1
  | 14 => exact iy 2
  | 15 => exact iy 3
  | 16 => exact iy 4
  | 17 => exact iy 5
  | 18 => exact iy 6
  | 19 | 20 | 21 | 22 | 23 | 24 =>
    simp [inputs, putSign, cap, shift, jet, values, HasLimit]
  | i + 25 =>
    simp only [values, show ¬i + 25 < 2 by omega, show i + 25 ≠ 4 by omega,
      show ¬i + 25 < 12 by omega, show ¬i + 25 < 19 by omega, show ¬i + 25 < 25 by omega,
      show i + 25 ≠ 19 by omega, and_false, ↓reduceIte, inputs, putSign,
      cap, shift, zpow_zero, one_mul]
    exact limit_const v _

theorem shift_one (w : ℕ → ℤ) (z : ℕ → F) : shift 1 w z = z := by
  funext i
  simp [shift]

theorem jet_chart₂ (u : ℕ → ℂ) (J : ℂ) {D W V : F} {d e l m y z I O : ℤ}
    {X P Q a b c : ℂ}
    (nk : k ≠ 0) (hs : s ≠ 0) (hk : v k < 1) (hs' : v s < 1)
    (hD : k ^ d * s ^ e = D) (hW : k ^ l * s ^ m = W)
    (hV : k ^ y * s ^ z = V) (H : Scale h v D)
    (ha : HasLimit v (D * (h.diff D / D)) (-a))
    (hb : HasLimit v (D * (h.diff W / W)) (-b))
    (hc : HasLimit v (D * (h.diff V / V)) (-c))
    (hx : HasLimit v (k ^ I * s ^ O * x) X)
    (hp : HasLimit v (W * R) P) (hY : HasLimit v (V * q) Q) :
    Chart v k s (wt (-1) I d l y) (wt 0 O e m z)
      (inputs h u J x R q) (values u J X P Q a b c) := by
  rw [← shift_one (wt 0 0 0 0 0) (inputs h u J x R q)]
  exact jet_chart u J nk nk hs one_ne_zero hk hs' rfl (by rw [one_zpow, mul_one]; exact hD)
    (by rw [one_zpow, mul_one]; exact hW) (by rw [one_zpow, mul_one]; exact hV)
    H ha hb hc (by rw [one_zpow, mul_one]; exact hx) hp hY

end QS.PressurePlace.SignedZero
