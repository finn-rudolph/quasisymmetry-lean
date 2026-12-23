module

public import QS.Proofs.PlaceTiltLiftTrack
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transfer calibrated rows, with all weights retained, to Taylor
coefficients plus the independent homogeneous column. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {a b : ℕ → ℂ}
  {X Y : Seq} {L H : J} {m : ℕ} {r : ℚ} {d : ℂ}

def powerS (X : Seq) : ℕ → Seq
  | 0 => scalar (.c 1)
  | j+1 => times (powerS X j) X

def mon (σ : ℕ → Seq) (m : ℕ) : ℕ → Seq
  | 0 => scalar (.c 1)
  | i+1 => if digit m i = 0 then mon σ m i else
      times (mon σ m i) (powerS (σ i) (digit m i))

def W := weight 1 1 1

def term (σ : ℕ → Seq) (D : ℤ) (e : ℤ × ℕ) : Seq :=
  let j := (D - deg W e.2).toNat
  times (scalar (.c e.1)) (times (powerS Z j) (mon σ e.2 48))

def row (σ : ℕ → Seq) (D : ℤ) : CPoly → Seq
  | [] => scalar (.c 0)
  | e :: l => plus (term σ D e) (row σ D l)

def diff (V X : Seq) (i : ℕ) :=
  times V (plus (times (scalar (.c i)) X)
    (times (scalar (.c (-1))) (eul X)))

def jets (V X : Seq) (b : ℕ) : ℕ → Seq
  | 0 => X
  | i+1 => diff V (jets V X b i) (b+i)

namespace Track

variable (l : Step v z f m r d) {σ : ℕ → Seq} {τ : ℕ → J} {w : ℕ → F} {D : ℤ}
include l

theorem pow (hx : Track v z f m a b x X L) (j : ℕ) :
    Track v z f m a b (x^j) (powerS X j) (hom.pow L j) := by
  induction j with
  | zero => rw [pow_zero,powerS,Spec.pow]; simpa only [Int.cast_one] using num l 1
  | succ j ih => rw [pow_succ,powerS,Spec.pow]; exact mul l ih hx

theorem mono_val (hs : ∀ i, Track v z f m a b (w i) (σ i) (τ i))
    {n : ℕ} (hm : n < 256 ^ 48) :
    Track v z f m a b (mono w n) (mon σ n 48) (hom.mon τ n 48) := by
  have he (j : ℕ) :
      Track v z f m a b (∏ i ∈ Finset.range j, w i ^ digit n i) (mon σ n j) (hom.mon τ n j) := by
    induction j with
    | zero => rw [mon,Spec.mon,Finset.prod_range_zero]; simpa only [Int.cast_one] using num l 1
    | succ i ih =>
      rw [Finset.prod_range_succ,mon,Spec.mon]
      split
      · rename_i hi; rw [hi,pow_zero,mul_one]; exact ih
      · exact mul l ih (pow l (hs i) _)
  convert he 48 using 1
  rw [mono_eq_prod _ (le_max_left n 48)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right n 48))
  intro i _ hi
  have h1 := le_of_not_gt (mt Finset.mem_range.mpr hi)
  have h2 := hm.trans_le (Nat.pow_le_pow_right (by decide) h1)
  rw [digit, Nat.div_eq_of_lt h2, Nat.zero_mod, pow_zero]

theorem term_val (hs : ∀ i, Track v z f m a b (z ^ cap W i * w i) (σ i) (τ i))
    (e : ℤ × ℕ) (he : e.2 < 256 ^ 48 ∧ deg W e.2 ≤ D) :
    Track v z f m a b (z^D * (e.1 * mono w e.2)) (term σ D e) (hom.term τ W D e) := by
  have hm := mono_val l hs he.1
  rw [mono_mul, mono_weight l.nz] at hm
  let j := (D - deg W e.2).toNat
  have heq : z^D * (e.1 * mono w e.2) =
      e.1 * (z^j * (z^deg W e.2 * mono w e.2)) := by
    rw [← mul_assoc (z^j), ← zpow_natCast, ← zpow_add₀ l.nz,
      Int.toNat_of_nonneg (sub_nonneg.mpr he.2), sub_add_cancel, mul_left_comm]
  rw [heq, Spec.term]
  have hh := mul l (num l e.1) (mul l (pow l (param l) j) hm)
  split
  · have hj : 0 < j := by unfold j; omega
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    have hzero : (hom.pow hom.Z j).a.val b = 0 ∧ (hom.pow hom.Z j).d.val b = 0 := by
      rw [hi,Spec.pow]
      simp [hom,spec,Spec.mul,J.times,J.val_prod,J.val_sum,val]
    have ha := hh.head
    have hd := hh.bound
    simp only [Spec.mul,J.times,J.val_prod,J.val_sum,hzero.1,hzero.2,
      show hom.M.val b = 0 by simp [hom,spec,val],
      show hom.N.val b = 0 by simp [hom,spec,val],mul_zero,zero_mul,add_zero] at ha hd
    exact ⟨by simpa [J.const,val,term,j] using ha,by simpa [J.const,val,term,j] using hd⟩
  · exact hh

theorem extract (hs : ∀ i, Track v z f m a b (z ^ cap W i * w i) (σ i) (τ i))
    {P : CPoly} (hg : Spec.goodRow W D P = true) :
    ∃ B, Track v z f m a b (z^D * eval w P) (row σ D P) B ∧
      B.d.val b = (hom.row τ W D P).val b := by
  induction P with
  | nil =>
    refine ⟨J.const (.c 0),?_,rfl⟩
    rw [row,eval_nil,mul_zero]
    simpa only [Int.cast_zero] using num l 0
  | cons e P ih =>
    simp only [Spec.goodRow,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨B,hB,hd⟩ := ih hg.2
    rw [eval_cons,mul_add,row]
    refine ⟨_,(term_val l hs e hg.1).add hB,?_⟩
    simp only [Spec.row,J.plus,J.val_sum,hd]

theorem deriv {i : ℕ} {u : F} {V : Seq} {T : J}
    (hr : b 8 = r) (hd : h.diff z = -u*z) (hu : u ≠ 0)
    (hV : Track v z f m a b (z^1*u) V T) (hx : Track v z f m a b (z^i*x) X L) :
    Track v z f m a b (z^(i+1)*h.diff x) (diff V X i) (hom.diff T L i) := by
  have he := mul l hV ((mul l (num l i) hx).add (mul l (num l (-1)) (euler l h hr hx)))
  have hp (i : ℕ) : h.diff (z^i) = -(i:F)*u*z^i := by
    induction i with
    | zero => simpa using h.diff_const 1
    | succ i ih => rw [pow_succ,h.diff_mul,ih,hd]; push_cast; ring
  have hz := l.nz
  convert he using 1 <;> try rfl
  rw [E,hd,mul_div_cancel_right₀ _ hz,h.diff_mul,hp,pow_succ]
  push_cast
  field_simp
  ring

end Track
end
end QS.PressurePlace.LiftJet.Line.Taylor
