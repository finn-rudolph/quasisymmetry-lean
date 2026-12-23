module

public import QS.Proofs.PlaceSpinLiftSymbol
public import QS.Lib.ParticularPlaceMotion
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Extracting the last coefficient of a normalized arclength row. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spec

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f u w : F} {h : Curve F k} {p : ℕ → ℂ}
  {S : Spec} {a b : F} {X Y : J} {A : F → Four ℂ → Prop}

noncomputable section

def Short (z : F) (A : F → Four ℂ → Prop) : Prop :=
  ∀ j : ℕ, 3 < j → A (z^j) (Four.scalar 0)

theorem short (sz : v z < 1) (hf : v (z^4) < v f) : Short z (Rep v u w f) := by
  intro j hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ j by omega)
  simp only [Rep, vec, Four.scalar, map_zero,zero_mul,add_zero,sub_zero,pow_add,mul_comm (z^4)]
  exact smaller (reg_pow sz.le _) hf

namespace Action

variable (l : Action h z S p A) {σ : ℕ → J} {y : ℕ → F} {W : ℕ → ℤ}
  {D : ℤ}

include l

theorem term (hz : z ≠ 0) (ht : Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i))) (e : ℤ × ℕ)
    (he : e.2 < 256 ^ 48 ∧ deg W e.2 ≤ D) :
    A (z^D * (e.1 * mono y e.2)) (J.atC p (S.term σ W D e)) := by
  have hm := l.mon hs he.1
  rw [mono_mul, mono_weight hz] at hm
  let j := (D - deg W e.2).toNat
  have heq : z^D * (e.1 * mono y e.2) =
      e.1 * (z^j * (z^deg W e.2 * mono y e.2)) := by
    rw [← mul_assoc (z^j), ← zpow_natCast, ← zpow_add₀ hz,
      Int.toNat_of_nonneg (sub_nonneg.mpr he.2), sub_add_cancel, mul_left_comm]
  rw [heq, Spec.term]
  split
  · rename_i hq
    have hu := l.times (l.num e.1) (l.times (ht j hq) hm)
    simpa [Four.times,Four.scalar,J.atC,J.const,val] using hu
  · exact l.mul (l.num _) (l.mul (l.pow l.param _) hm)

theorem extract (hz : z ≠ 0) (ht : Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i))) {P : CPoly}
    (hg : goodRow W D P = true) :
    ∃ B, A (z^D * eval y P) B ∧ B.d = (S.row σ W D P).val p := by
  induction P with
  | nil =>
    refine ⟨Four.scalar 0, ?_, by simp [Four.scalar,row,val]⟩
    simpa using l.const 0
  | cons e P ih =>
    simp only [goodRow, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨B,hB,hd⟩ := ih hg.2
    rw [eval_cons, mul_add]
    refine ⟨_,l.plus (l.term hz ht hs e hg.1) hB,?_⟩
    rw [row,J.val_sum,←hd]
    rfl

theorem vanish (hz : z ≠ 0) (ht : Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i))) {P : CPoly}
    (hg : goodRow W D P = true) (he : eval y P = 0) :
    (S.row σ W D P).val p = 0 := by
  obtain ⟨B,hB,hd⟩ := l.extract hz ht hs hg
  rw [he,mul_zero] at hB
  exact hd.symm.trans (l.last hB)

theorem same {σ' : ℕ → J} {y' : ℕ → F} (hz : z ≠ 0) (ht : Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i)))
    (hs' : ∀ i, A (z ^ cap W i * y' i) (J.atC p (σ' i))) {P P' : CPoly}
    (hg : goodRow W D P = true) (hg' : goodRow W D P' = true) (he : eval y P = eval y' P') :
    (S.row σ W D P).val p = (S.row σ' W D P').val p := by
  obtain ⟨B,hB,hd⟩ := l.extract hz ht hs hg
  obtain ⟨C,hC,hc⟩ := l.extract hz ht hs' hg'
  have hu := l.plus hB (l.times (l.const (-1)) hC)
  rw [map_neg,map_one,neg_one_mul,he,add_neg_cancel] at hu
  have hl := l.last hu
  simp [Four.plus,Four.times,Four.scalar] at hl
  rw [← hd,← hc]
  exact eq_of_add_neg_eq_zero hl

end Action

def diff (S : Spec) (V X : J) (i : ℕ) :=
  S.mul V (J.plus (S.mul (J.const (.c i)) X)
    (S.mul (J.const (.c (-1))) (J.eul S.R X)))

def jets (S : Spec) (V X : J) (b δ : ℕ) : ℕ → J
  | 0 => X
  | i+1 => S.diff V (S.jets V X b δ i) (b+i*δ)

theorem Action.diff (l : Action h z S p A)
    {δ i : ℕ} {L : F} {V : J}
    (hz : z ≠ 0) (hd : h.diff z = -L*z) (hL : L ≠ 0)
    (hV : A (z^δ*L) (J.atC p V)) (ha : A (z^i*a) (J.atC p X)) :
    A (z^(i+δ)*h.diff a) (J.atC p (S.diff V X i)) := by
  have hn := (show L ≠ 0 → h.diff z / z = -L from fun _ => by rw [hd,mul_div_cancel_right₀ _ hz])
  have he : A (E h z (z^i*a)) (J.atC p (J.eul S.R X)) := by
    rw [J.val_eul]; exact l.eul ha
  have hm := l.mul hV (l.add (l.mul (l.num i) ha) (l.mul (l.num (-1)) he))
  have hp (i : ℕ) : h.diff (z^i) = -(i:F)*L*z^i := by
    induction i with
    | zero =>
      have h1 := h.diff_const 1
      simpa using h1
    | succ i ih => rw [pow_succ,h.diff_mul,ih,hd]; push_cast; ring
  convert hm using 1
  case e'_2 => rfl
  rw [E,hn hL,h.diff_mul,hp,pow_add]
  push_cast
  field_simp
  ring

end
end QS.PressurePlace.LiftJet.Spec
