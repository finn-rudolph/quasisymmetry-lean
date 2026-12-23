module

public import QS.Proofs.PlaceMixtureCross
public import QS.Proofs.PlaceSpinLiftModel
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Row transfer for the projected cross term. See `PlaceSpinLiftSymbol`, `PlaceSpinLiftRow` and
`PlaceSpinLiftModel`. The two lower columns have orders 1 and S. Products feeding the last
projection are bc and cc. The row weights and packed monomials are unchanged. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Cross

open Formula Cert Face Rows J
open scoped LaurentSeries WithZero

noncomputable section

def mulJ (M N : Formula) (X Y : J) : J :=
  ⟨prod X.a Y.a,sum (prod X.a Y.b) (prod X.b Y.a),
   sum (prod X.a Y.c) (prod X.c Y.a),
   sum (sum (sum (prod X.a Y.d) (prod X.d Y.a))
     (prod M (sum (prod X.b Y.c) (prod X.c Y.b)))) (prod N (prod X.c Y.c))⟩

def eulJ (S R : Formula) (X : J) : J :=
  ⟨.c 0,X.b,prod S X.c,prod R X.d⟩

theorem val_timesJ (p : ℕ → ℂ) (M N : Formula) (X Y : J) :
    atC p (mulJ M N X Y) = times (M.val p) (N.val p) (atC p X) (atC p Y) := by
  simp only [atC,mulJ,times,val_sum,val_prod]

theorem val_eulJ (p : ℕ → ℂ) (S R : Formula) (X : J) :
    atC p (eulJ S R X) = eul (S.val p) (R.val p) (atC p X) := by
  norm_num [atC,eulJ,eul,val_prod,val]

end
structure Spec where
  M : Formula
  N : Formula
  L : Formula
  R : Formula
  Z : J

namespace Spec

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f u w : F} {h : Curve F k} {p : ℕ → ℂ}
  {S : Spec} {a b : F} {X Y : J}

noncomputable section

/-- Only these rules for the column map are used in transferring rows. -/
structure Action (h : Curve F k) (z : F) (S : Spec) (p : ℕ → ℂ)
    (A : F → Four ℂ → Prop) : Prop where
  const : ∀ a : ℂ, A (algebraMap ℂ F a) (Four.scalar a)
  plus : ∀ {a b X Y}, A a X → A b Y → A (a+b) (X.plus Y)
  times : ∀ {a b X Y}, A a X → A b Y →
    A (a*b) (Cross.times (S.M.val p) (S.N.val p) X Y)
  eul : ∀ {a X}, A a X → A (E h z a) (Cross.eul (S.L.val p) (S.R.val p) X)
  last : ∀ {X : Four ℂ}, A 0 X → X.d = 0
  param : A z (J.atC p S.Z)

theorem action (l : Scales h v z u w f (S.L.val p) (S.R.val p) (S.M.val p) (S.N.val p))
    (hz : Test h v z u w f (S.R.val p) z (J.atC p S.Z)) :
    Action h z S p (Test h v z u w f (S.R.val p)) where
  const := l.const
  plus := Scales.plus
  times := fun hx hy => l.prod hx hy
  eul := fun hx => l.euler hx
  last := fun he => l.last_zero he
  param := hz

def mul (S : Spec) := mulJ S.M S.N

def pow (S : Spec) (X : J) : ℕ → J
  | 0 => J.const (.c 1)
  | j+1 => S.mul (S.pow X j) X

def mon (S : Spec) (σ : ℕ → J) (m : ℕ) : ℕ → J
  | 0 => J.const (.c 1)
  | i+1 => if digit m i = 0 then S.mon σ m i else
      S.mul (S.mon σ m i) (S.pow (σ i) (digit m i))

/-- The extra power of z accounts for terms of lower weight. -/
def term (S : Spec) (σ : ℕ → J) (W : ℕ → ℤ) (D : ℤ) (e : ℤ × ℕ) : J :=
  let j := (D - deg W e.2).toNat
  if 3 < j then J.const (.c 0) else
    S.mul (J.const (.c e.1)) (S.mul (S.pow S.Z j) (S.mon σ e.2 48))

def row (S : Spec) (σ : ℕ → J) (W : ℕ → ℤ) (D : ℤ) : CPoly → Formula
  | [] => .c 0
  | e :: l => J.sum (S.term σ W D e).d (S.row σ W D l)

namespace Action

variable {A : F → Four ℂ → Prop}
variable (l : Action h z S p A)

include l

theorem num (n : ℤ) : A (n : F) (J.atC p (J.const (.c n))) := by
  rw [J.val_const,val]
  simpa only [map_intCast] using l.const (n : ℂ)

theorem add (ha : A a (J.atC p X)) (hb : A b (J.atC p Y)) :
    A (a+b) (J.atC p (J.plus X Y)) := by
  rw [J.val_plus]; exact l.plus ha hb

theorem mul (ha : A a (J.atC p X)) (hb : A b (J.atC p Y)) :
    A (a*b) (J.atC p (S.mul X Y)) := by
  rw [Spec.mul,val_timesJ]; exact l.times ha hb

theorem pow (ha : A a (J.atC p X)) (j : ℕ) :
    A (a^j) (J.atC p (S.pow X j)) := by
  induction j with
  | zero => rw [pow_zero,Spec.pow]; simpa only [Int.cast_one] using l.num 1
  | succ j ih => rw [pow_succ,Spec.pow]; exact l.mul ih ha

theorem mon {σ : ℕ → J} {y : ℕ → F} (hs : ∀ i, A (y i) (J.atC p (σ i)))
    {m : ℕ} (hm : m < 256 ^ 48) : A (mono y m) (J.atC p (S.mon σ m 48)) := by
  have he (j : ℕ) :
      A (∏ i ∈ Finset.range j, y i ^ digit m i) (J.atC p (S.mon σ m j)) := by
    induction j with
    | zero => rw [Spec.mon,Finset.prod_range_zero]; simpa only [Int.cast_one] using l.num 1
    | succ i ih =>
      rw [Finset.prod_range_succ,Spec.mon]
      split
      · rename_i hi; rw [hi,pow_zero,mul_one]; exact ih
      · exact l.mul ih (l.pow (hs i) _)
  convert he 48 using 1
  rw [mono_eq_prod _ (le_max_left m 48)]
  symm
  apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 48))
  intro i _ hi
  have h1 := le_of_not_gt (mt Finset.mem_range.mpr hi)
  have h2 := hm.trans_le (Nat.pow_le_pow_right (by decide) h1)
  rw [digit, Nat.div_eq_of_lt h2, Nat.zero_mod, pow_zero]

end Action
end
end Spec


namespace Spec
variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k z f u w : F} {h : Curve F k} {p : ℕ → ℂ}
  {S : Spec} {a b : F} {X Y : J} {A : F → Four ℂ → Prop}

noncomputable section

namespace Action

variable (l : Action h z S p A) {σ : ℕ → J} {y : ℕ → F} {W : ℕ → ℤ}
  {D : ℤ}

include l

theorem term (hz : z ≠ 0) (ht : LiftJet.Spec.Short z A)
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
    simpa [Cross.times,Four.scalar,J.atC,J.const,val] using hu
  · exact l.mul (l.num _) (l.mul (l.pow l.param _) hm)

theorem extract (hz : z ≠ 0) (ht : LiftJet.Spec.Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i))) {P : CPoly}
    (hg : LiftJet.Spec.goodRow W D P = true) :
    ∃ B, A (z^D * eval y P) B ∧ B.d = (S.row σ W D P).val p := by
  induction P with
  | nil =>
    refine ⟨Four.scalar 0, ?_, by simp [Four.scalar,row,val]⟩
    simpa using l.const 0
  | cons e P ih =>
    simp only [LiftJet.Spec.goodRow, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨B,hB,hd⟩ := ih hg.2
    rw [eval_cons, mul_add]
    refine ⟨_,l.plus (l.term hz ht hs e hg.1) hB,?_⟩
    rw [row,J.val_sum,←hd]
    rfl

theorem vanish (hz : z ≠ 0) (ht : LiftJet.Spec.Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i))) {P : CPoly}
    (hg : LiftJet.Spec.goodRow W D P = true) (he : eval y P = 0) :
    (S.row σ W D P).val p = 0 := by
  obtain ⟨B,hB,hd⟩ := l.extract hz ht hs hg
  rw [he,mul_zero] at hB
  exact hd.symm.trans (l.last hB)

theorem same {σ' : ℕ → J} {y' : ℕ → F} (hz : z ≠ 0) (ht : LiftJet.Spec.Short z A)
    (hs : ∀ i, A (z ^ cap W i * y i) (J.atC p (σ i)))
    (hs' : ∀ i, A (z ^ cap W i * y' i) (J.atC p (σ' i))) {P P' : CPoly}
    (hg : LiftJet.Spec.goodRow W D P = true) (hg' : LiftJet.Spec.goodRow W D P' = true) (he : eval y P = eval y' P') :
    (S.row σ W D P).val p = (S.row σ' W D P').val p := by
  obtain ⟨B,hB,hd⟩ := l.extract hz ht hs hg
  obtain ⟨C,hC,hc⟩ := l.extract hz ht hs' hg'
  have hu := l.plus hB (l.times (l.const (-1)) hC)
  rw [map_neg,map_one,neg_one_mul,he,add_neg_cancel] at hu
  have hl := l.last hu
  simp [Four.plus,Cross.times,Four.scalar] at hl
  rw [← hd,← hc]
  exact eq_of_add_neg_eq_zero hl

end Action

def diff (S : Spec) (V X : J) (i : ℕ) :=
  S.mul V (J.plus (S.mul (J.const (.c i)) X)
    (S.mul (J.const (.c (-1))) (eulJ S.L S.R X)))

def jets (S : Spec) (V X : J) (b δ : ℕ) : ℕ → J
  | 0 => X
  | i+1 => S.diff V (S.jets V X b δ i) (b+i*δ)

theorem Action.diff (l : Action h z S p A)
    {δ i : ℕ} {L : F} {V : J}
    (hz : z ≠ 0) (hd : h.diff z = -L*z) (hL : L ≠ 0)
    (hV : A (z^δ*L) (J.atC p V)) (ha : A (z^i*a) (J.atC p X)) :
    A (z^(i+δ)*h.diff a) (J.atC p (S.diff V X i)) := by
  have hn := (show L ≠ 0 → h.diff z / z = -L from fun _ => by rw [hd,mul_div_cancel_right₀ _ hz])
  have he : A (E h z (z^i*a)) (J.atC p (eulJ S.L S.R X)) := by
    rw [val_eulJ]; exact l.eul ha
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

end Spec
structure Model where
  S : Spec
  X : J
  V : J
  U : J
  δ : ℕ
  param : ℕ → Formula

namespace Model

noncomputable section

def W (B : Model) := weight 1 B.δ 1

def σ (B : Model) : ℕ → J
  | 0 | 1 => J.const (.c 1)
  | 4 => B.X
  | i => if i < 4 then J.const (B.param i) else
    if i < 12 then B.S.jets B.V (J.plus B.X B.V) B.δ B.δ (i-5) else
    if i < 19 then B.S.jets B.V B.U 1 B.δ (i-12) else
    if i < 25 then J.const (.c 0) else J.const (B.param i)

def row (B : Model) (D : ℤ) (P : CPoly) := B.S.row B.σ B.W D P

def ric (B : Model) :=
  let s := B.S
  let n := J.const (B.param 2)
  let q := s.mul (s.pow s.Z (2*B.δ))
    (J.plus (s.mul n (J.plus n (s.mul (J.const (.c (-1))) (s.mul n (s.pow s.Z 4)))))
      (s.mul (s.mul (J.const (.c 2)) n) (s.mul s.Z B.U)))
  J.plus (s.diff B.V B.X B.δ) (s.mul (J.const (.c (-1))) (J.plus (s.mul B.X B.X) q))

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {a c : ℕ → ℂ}
  {B : Model} {A : F → Four ℂ → Prop}

structure Fit (h : Curve F k) (x p Y : F) (B : Model) (a c : ℕ → ℂ)
    (A : F → Four ℂ → Prop) : Prop where
  motion : Motion h (c 2) x p Y
  act : Spec.Action h k⁻¹ B.S a A
  short : LiftJet.Spec.Short k⁻¹ A
  param : ∀ i, (i = 2 ∨ i = 3 ∨ 25 ≤ i) → (B.param i).val a = c i
  X : A (k⁻¹ ^ B.δ * x) (J.atC a B.X)
  V : A (k⁻¹ ^ B.δ * (p-x)) (J.atC a B.V)
  U : A (k⁻¹ * Y) (J.atC a B.U)

namespace Fit

variable (l : Fit h x p Y B a c A)
include l

theorem dz : h.diff k⁻¹ = -(p-x)*k⁻¹ := by
  rw [h.diff_inv k l.motion.nk,l.motion.speed,mul_div_cancel_left₀ _ l.motion.nk]

theorem speed : p-x ≠ 0 := by
  intro he
  exact h.diff_k_ne (by rw [l.motion.speed,he,mul_zero])

theorem deriv {g : F} {j : ℕ} {G : J} (hg : A (k⁻¹^j*g) (J.atC a G)) (i : ℕ) :
    A (k⁻¹^(j+i*B.δ) * h.diff^[i] g) (J.atC a (B.S.jets B.V G j B.δ i)) := by
  induction i with
  | zero => simpa [Spec.jets] using hg
  | succ i ih =>
    rw [Spec.jets,Function.iterate_succ_apply',Nat.succ_mul,← add_assoc]
    exact l.act.diff (inv_ne_zero l.motion.nk) l.dz l.speed l.V ih

theorem inputs (i : ℕ) :
    A (k⁻¹ ^ cap B.W i * jet h x p Y c i) (J.atC a (B.σ i)) := by
  have hp := l.act.add l.X l.V
  rw [← mul_add, add_sub_cancel] at hp
  have hy : A (k⁻¹^1*Y) (J.atC a B.U) := by rw [pow_one]; exact l.U
  have hc (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : A (algebraMap ℂ F (c i)) (J.atC a (J.const (B.param i))) := by
    rw [J.val_const,l.param i hi]; exact l.act.const _
  have hone : A 1 (J.atC a (J.const (.c 1))) := by simpa using l.act.num 1
  have hz : A 0 (J.atC a (J.const (.c 0))) := by simpa using l.act.num 0
  match i with
  | 0 => simpa [cap,W,weight,jet,σ,l.motion.nk] using hone
  | 1 => simpa [cap,W,weight,jet,σ,l.motion.nk] using hone
  | 2 => simpa [cap,W,weight,jet,σ] using hc 2 (by decide)
  | 3 => simpa [cap,W,weight,jet,σ] using hc 3 (by decide)
  | 4 => simpa [cap,W,weight,jet,σ] using l.X
  | 5 =>
    rw [show cap B.W 5 = ((B.δ+0*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hp 0
  | 6 =>
    rw [show cap B.W 6 = ((B.δ+1*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hp 1
  | 7 =>
    rw [show cap B.W 7 = ((B.δ+2*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 2
  | 8 =>
    rw [show cap B.W 8 = ((B.δ+3*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 3
  | 9 =>
    rw [show cap B.W 9 = ((B.δ+4*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 4
  | 10 =>
    rw [show cap B.W 10 = ((B.δ+5*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 5
  | 11 =>
    rw [show cap B.W 11 = ((B.δ+6*B.δ : ℕ) : ℤ) by simp [cap,W,weight]; ring, zpow_natCast]
    exact l.deriv hp 6
  | 12 =>
    rw [show cap B.W 12 = ((1+0*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 0
  | 13 =>
    rw [show cap B.W 13 = ((1+1*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 1
  | 14 =>
    rw [show cap B.W 14 = ((1+2*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 2
  | 15 =>
    rw [show cap B.W 15 = ((1+3*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 3
  | 16 =>
    rw [show cap B.W 16 = ((1+4*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 4
  | 17 =>
    rw [show cap B.W 17 = ((1+5*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 5
  | 18 =>
    rw [show cap B.W 18 = ((1+6*B.δ : ℕ) : ℤ) by simp [cap,W,weight], zpow_natCast]
    exact l.deriv hy 6
  | 19 | 20 | 21 | 22 | 23 | 24 => simpa [cap,W,weight,jet,σ] using hz
  | i + 25 =>
    have h1 : ¬ i+25 < 19 := by omega
    have h2 : ¬ i+25 < 25 := by omega
    have h3 : ¬ i+25 < 12 := by omega
    have h4 : ¬ i+25 < 4 := by omega
    simp only [cap,h1,↓reduceIte,zpow_zero,one_mul]
    change A (algebraMap ℂ F (c (i+25))) (J.atC a (B.σ (i+25)))
    rw [σ, ite_eq_right h4, ite_eq_right h3, ite_eq_right h1, ite_eq_right h2] <;> try omega
    exact hc _ (by omega)

theorem vanish {P : CPoly} {D : ℤ}
    (hg : LiftJet.Spec.goodRow B.W D P = true) (he : eval (jet h x p Y c) P = 0) :
    (B.row D P).val a = 0 :=
  l.act.vanish (inv_ne_zero l.motion.nk) l.short l.inputs hg he

theorem riccati : B.ric.d.val a = 0 := by
  have hn : A (algebraMap ℂ F (c 2)) (J.atC a (J.const (B.param 2))) := by
    rw [J.val_const,l.param 2 (by decide)]; exact l.act.const _
  have q := l.act.mul (l.act.pow l.act.param (2*B.δ))
    (l.act.add (l.act.mul hn (l.act.add hn (l.act.mul (l.act.num (-1))
      (l.act.mul hn (l.act.pow l.act.param 4)))))
      (l.act.mul (l.act.mul (l.act.num 2) hn) (l.act.mul l.act.param l.U)))
  have he := l.act.add (l.act.diff (inv_ne_zero l.motion.nk) l.dz l.speed l.V l.X)
    (l.act.mul (l.act.num (-1)) (l.act.add (l.act.mul l.X l.X) q))
  have hr : k⁻¹^(B.δ+B.δ)*h.diff x +
      ((-1 : ℤ) : F) * (k⁻¹^B.δ*x*(k⁻¹^B.δ*x) + k⁻¹^(2*B.δ) *
        (algebraMap ℂ F (c 2) * (algebraMap ℂ F (c 2) + ((-1 : ℤ) : F) *
           (algebraMap ℂ F (c 2)*k⁻¹^4)) +
         ((2 : ℤ) : F)*algebraMap ℂ F (c 2)*(k⁻¹*(k⁻¹*Y)))) = 0 := by
    rw [l.motion.tilt,two_mul B.δ,pow_add,div_eq_mul_inv,← inv_pow,← inv_pow]
    push_cast
    ring
  rw [hr] at he
  exact l.act.last he

end Fit
end
end Model

end QS.PressurePlace.LiftJet.Cross
