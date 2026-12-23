module

public import QS.Proofs.PlaceTiltLiftTrackRow
public import QS.Proofs.PlaceMixtureLow
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Apply `PlaceTiltLiftTrackRow` with the bounded weight at the half-speed pole. The same step
controls arbitrarily many coefficients. Here D preserves order. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f x y : F} {h : Curve F k} {a b : ℕ → ℂ}
  {X Y : Seq} {L H : J} {m : ℕ} {r : ℚ} {d : ℂ}

def weightB := weight 1 0 0

def boundedTerm (σ : ℕ → Seq) (D : ℤ) (e : ℤ × ℕ) : Seq :=
  let j := (D - deg weightB e.2).toNat
  times (scalar (.c e.1)) (times (powerS Z j) (mon σ e.2 48))

def boundedRow (σ : ℕ → Seq) (D : ℤ) : CPoly → Seq
  | [] => scalar (.c 0)
  | e :: l => plus (boundedTerm σ D e) (boundedRow σ D l)


variable (l : Step v z f m r d) {σ : ℕ → Seq} {τ : ℕ → J} {w : ℕ → F} {D : ℤ}
include l

theorem term_val (hs : ∀ i, Track v z f m a b (z ^ cap weightB i * w i) (σ i) (τ i))
    (e : ℤ × ℕ) (he : e.2 < 256 ^ 48 ∧ deg weightB e.2 ≤ D) :
    Track v z f m a b (z^D * (e.1 * mono w e.2)) (boundedTerm σ D e) (hom.term τ weightB D e) := by
  have hm := Track.mono_val l hs he.1
  rw [mono_mul, mono_weight l.nz] at hm
  let j := (D - deg weightB e.2).toNat
  have heq : z^D * (e.1 * mono w e.2) =
      e.1 * (z^j * (z^deg weightB e.2 * mono w e.2)) := by
    rw [← mul_assoc (z^j), ← zpow_natCast, ← zpow_add₀ l.nz,
      Int.toNat_of_nonneg (sub_nonneg.mpr he.2), sub_add_cancel, mul_left_comm]
  rw [heq, Spec.term]
  have hh := Track.mul l (Track.num l e.1) (Track.mul l (Track.pow l (Track.param l) j) hm)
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
    exact ⟨by simpa [J.const,val,boundedTerm,j] using ha,by simpa [J.const,val,boundedTerm,j] using hd⟩
  · exact hh

theorem extract (hs : ∀ i, Track v z f m a b (z ^ cap weightB i * w i) (σ i) (τ i))
    {P : CPoly} (hg : Spec.goodRow weightB D P = true) :
    ∃ B, Track v z f m a b (z^D * eval w P) (boundedRow σ D P) B ∧
      B.d.val b = (hom.row τ weightB D P).val b := by
  induction P with
  | nil =>
    refine ⟨J.const (.c 0),?_,rfl⟩
    rw [boundedRow,eval_nil,mul_zero]
    simpa only [Int.cast_zero] using Track.num l 0
  | cons e P ih =>
    simp only [Spec.goodRow,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    obtain ⟨B,hB,hd⟩ := ih hg.2
    rw [eval_cons,mul_add,boundedRow]
    refine ⟨_,(term_val l hs e hg.1).add hB,?_⟩
    simp only [Spec.row,J.plus,J.val_sum,hd]

theorem deriv {u : F} {V : Seq} {T : J}
    (hr : b 8 = r) (hd : h.diff z = -u*z) (hu : u ≠ 0)
    (hV : Track v z f m a b u V T) (hx : Track v z f m a b x X L) :
    Track v z f m a b (h.diff x) (diff V X 0) (hom.diff T L 0) := by
  have he := Track.mul l hV ((Track.mul l (Track.num l 0) hx).add
    (Track.mul l (Track.num l (-1)) (Track.euler l h hr hx)))
  convert he using 1 <;> try rfl
  rw [E,hd,mul_div_cancel_right₀ _ l.nz]
  push_cast
  field_simp
  <;> ring

end
end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
