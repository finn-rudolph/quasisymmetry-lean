module

public import QS.Lib.ClockSylvesterArithmetic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

/-! Fraction-free evaluation of a fixed-size Sylvester determinant. The target here is directly in
ZMod p. The same procedure will check coprimality via a nonzero resultant. -/

@[expose] public section
namespace QS.ClockProfile.Modular
open Polynomial

/-- With descending inputs of lengths m+1 and n+1, return a pair
(F,V) such that F times the original resultant equals V modulo M.
Leading zeros are retained until their degree correction is applied. -/
noncomputable def resLoop (M : ℕ) (fuel : ℕ) :
    ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → Option (ℕ × ℕ) :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ → ℕ → ℕ → Option (ℕ × ℕ))
    (fun _ _ _ _ _ _ => none)
    (fun _ r m n f g F C =>
      bif Nat.beq n 0 then some (F, Nat.mod (Nat.mul C (Nat.mod (Nat.pow (headN g) m) M)) M)
      else bif Nat.beq m 0 then some (F, Nat.mod (Nat.mul C (Nat.mod (Nat.pow (headN f) n) M)) M)
      else bif Nat.blt m n then r n m g f F (Nat.mod (Nat.mul C (negPow M (Nat.mul m n))) M)
      else bif Nat.beq (headN g) 0 then r m (Nat.sub n 1) f (tailN g) F (Nat.mod (Nat.mul C (headN f)) M)
      else forceN (headN g) (fun b => forceN (headN f) (fun a =>
             forceN (Nat.mod (Nat.mul F (Nat.mod (Nat.pow b n) M)) M) (fun F' =>
             forceN (Nat.mod (Nat.mul (Nat.mul C b) (negPow M n)) M) (fun C' =>
               r (Nat.sub m 1) n (combPad M b (Nat.sub M a) (tailN f) (tailN g)) g F' C'))))) fuel

private theorem res_drop_step (M a b : ℕ) (xs ys : List ℕ) (ha : a ≤ M)
    (hle : ys.length ≤ xs.length) (hx : 0 < xs.length) :
    (b : ZMod M)^ys.length *
      (descending M (a::xs)).resultant (descending M (b::ys)) xs.length ys.length =
    (-1)^ys.length * b * (descending M (combPad M b (M-a) xs ys)).resultant
      (descending M (b::ys)) (xs.length-1) ys.length := by
  let r := descending M (combPad M b (M-a) xs ys)
  let g := descending M (b::ys)
  let f := descending M (a::xs)
  let q : Polynomial (ZMod M) := -C (a : ZMod M) * X ^ (xs.length - ys.length)
  have hr : r = C (b : ZMod M) * f + g * q := descending_reduce _ _ _ _ _ ha hle
  have hq : q.natDegree + ys.length ≤ xs.length := by
    have hd : q.natDegree ≤ xs.length - ys.length := by
      dsimp [q]; rw [← map_neg]; apply natDegree_C_mul_X_pow_le
    omega
  have hg : g.natDegree ≤ ys.length := descending_natDegree_le _ _ (by simp)
  have hd : r.natDegree ≤ xs.length - 1 := descending_natDegree_le _ _ (by rw [combPad_length]; omega)
  calc
    _ = (C (b : ZMod M) * f).resultant g xs.length ys.length := (resultant_C_mul_left ..).symm
    _ = r.resultant g xs.length ys.length := by rw [hr, resultant_add_mul_left _ _ _ _ _ hq hg]
    _ = _ := by
      conv_lhs => rw [show xs.length = (xs.length-1)+1 by omega, resultant_succ_left_deg _ _ _ _ hd]
      rw [show g.coeff ys.length = b from descending_top ..]

/-- The accumulator invariant holds for any successful return, for an arbitrary positive modulus. -/
theorem resLoop_sound {M : ℕ} (hm : 0 < M) (fuel m n : ℕ) (f g : List ℕ)
    (hf : f.length = m+1) (hg : g.length = n+1)
    (bf : ∀ v ∈ f, v < M) (bg : ∀ v ∈ g, v < M)
    (F C Fout V : ℕ) (R : ZMod M)
    (hinv : R * F = C * (descending M f).resultant (descending M g) m n)
    (hr : resLoop M fuel m n f g F C = some (Fout,V)) : R * Fout = V := by
  induction fuel generalizing m n f g F C with
  | zero => contradiction
  | succ k ih =>
    cases f with
    | nil => simp at hf
    | cons a xs =>
      cases g with
      | nil => simp at hg
      | cons b ys =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hf hg
        subst m; subst n
        change (bif Nat.beq ys.length 0 then some (F,(C * (b ^ xs.length % M)) % M)
          else bif Nat.beq xs.length 0 then some (F,(C * (a ^ ys.length % M)) % M)
          else bif Nat.blt xs.length ys.length then resLoop M k ys.length xs.length (b::ys) (a::xs) F
            (C * negPow M (xs.length * ys.length) % M)
          else bif Nat.beq b 0 then resLoop M k xs.length (ys.length-1) (a::xs) ys F (C*a%M)
          else forceN b (fun b' => forceN a (fun a' => forceN (F*(b'^ys.length%M)%M) (fun F' =>
            forceN (C*b'*negPow M ys.length%M) (fun C' =>
              resLoop M k (xs.length-1) ys.length (combPad M b' (M-a') xs ys) (b::ys) F' C'))))) =
              some (Fout,V) at hr
        cases ys with
        | nil =>
          simp [Nat.beq_eq] at hr
          obtain ⟨rfl,rfl⟩ := hr
          simpa [descending] using hinv
        | cons y yt =>
          simp only [List.length_cons, raw_beq_false (Nat.succ_ne_zero _), Bool.cond_false] at hr
          cases xs with
          | nil =>
            simp at hr
            obtain ⟨rfl,rfl⟩ := hr
            simpa [descending] using hinv
          | cons x xt =>
            let xs := x :: xt
            let ys := y :: yt
            change R * F = C * (descending M (a::xs)).resultant (descending M (b::ys)) xs.length ys.length at hinv
            have hxs : 0 < xs.length := by simp [xs]
            have hys : 0 < ys.length := by simp [ys]
            simp only [List.length_cons, raw_beq_false (Nat.succ_ne_zero _), Bool.cond_false,
              forceN_eq] at hr
            by_cases hlt : xs.length < ys.length
            · have ht := Nat.blt_eq.mpr hlt
              apply ih _ _ (b::ys) (a::xs) rfl rfl bg bf F (C * negPow M (xs.length * ys.length) % M)
              · rw [hinv, resultant_comm]
                simp [cast_negPow hm, mul_assoc]
              · dsimp [xs, ys] at ht
                simpa only [xs, ys, List.length_cons, ht, Bool.cond_true] using hr
            · have hfalse : Nat.blt xs.length ys.length = false := Bool.eq_false_iff.mpr (fun e => hlt (Nat.blt_eq.mp e))
              dsimp [xs, ys] at hfalse
              simp only [hfalse, Bool.cond_false] at hr
              by_cases hb : b = 0
              · subst b
                apply ih xs.length (ys.length-1) (a::xs) ys rfl (by omega) bf (fun v hv => bg v (List.mem_cons_of_mem _ hv)) F (C*a%M) _ hr
                rw [hinv]
                have hg0 : descending M (0::ys) = descending M ys := by simp [descending]
                have hdeg : (descending M ys).natDegree ≤ ys.length-1 := descending_natDegree_le _ _ (by omega)
                rw [hg0]
                conv_lhs => arg 2; rw [show ys.length = (ys.length-1)+1 by omega,
                  resultant_add_right_deg _ _ _ _ 1 hdeg]
                simp [descending_top, mul_assoc]
              · simp only [raw_beq_false hb, Bool.cond_false] at hr
                apply ih (xs.length-1) ys.length (combPad M b (M-a) xs ys) (b::ys)
                  (by rw [combPad_length]; omega) rfl (combPad_bounded hm _ _ _ _) bg
                  (F*(b^ys.length%M)%M) (C*b*negPow M ys.length%M) _ hr
                have hs := res_drop_step M a b xs ys (bf a (by simp)).le (by omega) hxs
                simp only [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, cast_negPow hm]
                linear_combination (b : ZMod M)^ys.length * hinv + (C : ZMod M) * hs

end QS.ClockProfile.Modular
