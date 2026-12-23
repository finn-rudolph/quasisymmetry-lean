module

public import QS.Proofs.TransverseSeventhRead
public import QS.Proofs.TransverseSeventhProject
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! A strict bound kills each term of the difference. A positive
curvature power and a matched pair of jets both supply the same
factor 1-t². Retaining this factor makes the argument valid at t = ±1. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast.Angle.Seventh

open Cert
open Signed hiding plus minus
open ParticularAlg.Fast.Branch.Signed.NRow

noncomputable section

variable [CharZero LField] {z : Jet LField} (u : Signed z)

private theorem param_mem (i : ℕ) : params z i ∈ u.R := by
  match i with
  | 0 | 1 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
    16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | _+39 => exact zero_mem _
  | 2 | 3 => exact one_mem _
  | 26 | 27 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 =>
    simp only [params]
    exact u.scalar _
  | 25 =>
    simp only [params,div_eq_mul_inv]
    exact mul_mem (u.scalar _) (u.invNat 4)
  | 28 =>
    simp only [params,div_eq_mul_inv]
    exact mul_mem (u.scalar _) (u.invNat 3)
  | 29 =>
    simp only [params,div_eq_mul_inv]
    exact sub_mem (u.scalar _) (mul_mem (mul_mem (u.scalar _) (u.scalar _)) (u.invNat 4))

private theorem mono_mem (pair : Bool) (P T : ℕ → u.R) (m : ℕ) :
    mono (normalized u pair (params z) P T) m ∈ u.R := by
  let C := fun i => (⟨params z i,param_mem u i⟩ : u.R)
  let a := if pair then isotropic u.chart.x (algebraMap ℂ _ u.j)
      (algebraMap ℂ _ (2:ℂ)⁻¹) C P T
    else cartesian u.chart.x u.chart.t (algebraMap ℂ _ u.j)
      (algebraMap ℂ _ (2:ℂ)⁻¹) C P T
  have he : (fun i => u.R.val (a i)) = normalized u pair (params z) P T := by
    cases pair <;> simp only [a,normalized,cartesian,isotropic,Bool.false_eq_true,↓reduceIte,
      map_slots,map_mul,map_add,map_sub,map_one,map_zero] <;> rfl
  rw [← he,mono]
  exact prod_mem fun i _ => pow_mem (a i).2 _

/-- After taking the norm factor a strict inequality leaves a
positive power of c, independent of how the factor was obtained. -/
private theorem drop_norm (hl : c z^2 = l z*y z*(1-u.t^2)) {n : ℕ} (hn : n ≤ 6)
    {a b : LField} (hm : c z^n * a = (1-u.t^2)*b) (hb : b ∈ u.R) :
    u.Small (factor z * a) := by
  have h : factor z * a = c z^(7-n)*b := by
    apply mul_left_cancel₀ (pow_ne_zero n (show c z ≠ 0 from inv_ne_zero u.pn))
    rw [← mul_assoc (c z^n) (c z^(7-n)),← pow_add,Nat.add_sub_of_le (by omega : n ≤ 7),
      mul_left_comm,hm,factor,show c z^7 = c z^5*c z^2 by ring,hl]
    ring
  rw [h,show 7-n = (6-n)+1 by omega,pow_succ',mul_assoc]
  exact Small.left (mul_mem (pow_mem u.cm _) hb)

private theorem drop_low {n : ℕ} (hn : n ≤ 5) {a : LField} (hm : c z^n*a ∈ u.R) :
    u.Small (factor z * a) := by
  have h : factor z * a = l z * (y z * (c z^(5-n)*(c z^n*a))) := by
    rw [← mul_assoc (c z^(5-n)),← pow_add,Nat.sub_add_cancel hn,factor]
    ring
  rw [h]
  exact Small.right (mul_mem u.chart.y.2 (mul_mem (pow_mem u.cm _) hm))

variable {u} {P T : ℕ → u.R}

private theorem Jets.regular_term (h : Jets u P T) (hk : z.K*z.r = 1)
    (hc : z.K*c z^2 = y z*(1-u.t^2)) {m : ℕ}
    (hf : (bif Nat.beq (digit m 0) 0 then Nat.ble (degree m) 5
      else Nat.ble (degree m + digit m 0) 6) = true) :
    u.Small (factor z * mono (input z) m) := by
  have hm := (h.scaled false z.K (params z)).monomial m
  have hr : z.K⁻¹ = z.r := inv_eq_of_mul_eq_one_right hk
  rw [hr] at hm
  simp only [plus,minus,Bool.false_eq_true,↓reduceIte,one_pow,mul_one] at hm
  have hb : z.r^(digit m 1)*mono (normalized u false (params z) P T) m ∈ u.R :=
    mul_mem (pow_mem (show z.r ∈ u.R by rw [← hr]; exact u.lm) _) (mono_mem u false P T m)
  by_cases hd : digit m 0 = 0
  · have hh : degree m ≤ 5 := by simpa [hd] using hf
    apply drop_low u hh
    rw [show input z = rawSlots u false z.K z.r (params z) from rfl,hm,hd,pow_zero,one_mul]
    exact hb
  have hh : degree m + digit m 0 ≤ 6 := by simpa [hd] using hf
  have hp : 0 < digit m 0 := Nat.pos_of_ne_zero hd
  refine drop_norm u (norm_eq u hk hc) hh (b := y z * (y z*(1-u.t^2))^(digit m 0-1) *
    (z.r^(digit m 1)*mono (normalized u false (params z) P T) m)) ?_ ?_
  · rw [show input z = rawSlots u false z.K z.r (params z) from rfl,
      pow_add,mul_comm (c z^degree m),mul_assoc,hm]
    have he : c z^digit m 0 * (c z*z.K)^digit m 0 =
        y z*(1-u.t^2) * (y z*(1-u.t^2))^(digit m 0-1) := by
      rw [← mul_pow,show c z*(c z*z.K) = z.K*c z^2 by ring,hc,← pow_succ',Nat.sub_add_cancel hp]
    rw [← mul_assoc,← mul_assoc,he]
    ring
  exact mul_mem (mul_mem u.chart.y.2 (pow_mem (mul_mem u.chart.y.2
    (sub_mem (one_mem _) (pow_mem u.chart.t.2 _))) _)) hb

private theorem Jets.paired_term (h : Jets u P T) (hk : z.K*z.r = 1)
    (hc : z.K*c z^2 = y z*(1-u.t^2)) {m : ℕ}
    (hf : (Nat.beq (digit m 0) 0 && Nat.ble (degree m) 6 &&
        Nat.blt 0 (plusCount m) && Nat.blt 0 (minusCount m)) = true) :
    u.Small (factor z * mono (rawSlots u true z.K z.r (params z)) m) := by
  simp only [Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq,Nat.blt_eq] at hf
  obtain ⟨⟨⟨hd,hh⟩,hp⟩,hq⟩ := hf
  have hm := (h.scaled true z.K (params z)).monomial m
  have hr : z.K⁻¹ = z.r := inv_eq_of_mul_eq_one_right hk
  rw [hr] at hm
  simp only [plus,minus,↓reduceIte,hd,pow_zero,one_mul] at hm
  have h₁ : (1+u.t)^plusCount m = (1+u.t)*(1+u.t)^(plusCount m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hp]
  have h₂ : (1-u.t)^minusCount m = (1-u.t)*(1-u.t)^(minusCount m-1) := by
    rw [← pow_succ',Nat.sub_add_cancel hq]
  refine drop_norm u (norm_eq u hk hc) hh (b := z.r^digit m 1 * (1+u.t)^(plusCount m-1) *
    (1-u.t)^(minusCount m-1) * mono (normalized u true (params z) P T) m) ?_ ?_
  · rw [hm,h₁,h₂]
    ring
  exact mul_mem (mul_mem (mul_mem (pow_mem (show z.r ∈ u.R by rw [← hr]; exact u.lm) _)
    (pow_mem (add_mem (one_mem _) u.chart.t.2) _)) (pow_mem (sub_mem (one_mem _) u.chart.t.2) _))
    (mono_mem u true P T m)

private theorem small_sum {p : CPoly} {v : ℕ → LField} {f : ℕ → Bool}
    (hs : ∀ {m}, f m = true → u.Small (factor z * mono v m))
    (hp : p.all (fun e => f e.2) = true) : u.Small (factor z * eval v p) := by
  induction p with
  | nil =>
    rw [eval_nil,mul_zero]
    exact ⟨0,0,by simp⟩
  | cons e p ih =>
    rw [List.all_cons,Bool.and_eq_true] at hp
    rw [eval_cons,mul_add,mul_left_comm]
    exact ((hs hp.1).scale (intCast_mem _ _)).add (ih hp.2)

private theorem split_difference (v : ℕ → LField) (p : CPoly) :
    eval v (difference p) = eval v (regular p) + eval v (special p) := by
  unfold regular special
  generalize difference p = q
  induction q with
  | nil => simp
  | cons t q ih =>
    cases h : high t.2 <;> simp only [List.filter_cons,h,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,↓reduceIte,eval_cons,ih] <;> ac_rfl

private theorem combine {x y v a b : LField} (s : x + -y = a + b)
    (ha : u.Small (factor z * a)) (hb : u.Small (factor z * (b + -v))) :
    u.Small (factor z * (x - (y + v))) := by
  rw [sub_add_eq_sub_sub,sub_eq_add_neg,sub_eq_add_neg,s,add_assoc,mul_add]
  exact ha.add hb

theorem Jets.lower (h : Jets u P T) (hk : z.K*z.r = 1)
    (hc : z.K*c z^2 = y z*(1-u.t^2)) {p : CPoly} (hp : lowerWeights p = true) :
    u.Small (factor z * (eval (input z) p -
      (eval (input z) cart + eval (rawSlots u true z.K z.r (params z)) iso))) := by
  simp only [lowerWeights,Bool.and_eq_true] at hp
  obtain ⟨⟨⟨ha,hb⟩,hd⟩,he⟩ := hp
  have a := small_sum (h.regular_term hk hc) ha
  have b := small_sum (h.paired_term hk hc) he
  rw [error,eval_addP,eval_negP,signed_eval u z.K z.r _ hb hd] at b
  rw [show rawSlots u false z.K z.r (params z) = input z from rfl] at b
  have s := split_difference (input z) p
  rw [difference,eval_addP,eval_negP] at s
  with_reducible_and_instances exact combine s a b

end
end QS.RankTransverse.V.Fast.Angle.Seventh
