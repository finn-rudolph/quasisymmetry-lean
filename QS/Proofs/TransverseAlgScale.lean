module

public import QS.Proofs.TransverseAlgContact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Leading powers with a specified additive precision. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Joint

open QS.MixedArc Tilt

structure Scale (v : QS.MixedArc.Place F) where
  ρ : F
  w : ℚ
  ε : ℚ
  pole : v.Exact ρ (-w)
  pos : 0 < ε
  gap : ε ≤ w-1

variable {v : QS.MixedArc.Place F} {s : Scale v} {n m : ℕ} {a b c d : F}

structure Lead (s : Scale v) (n : ℕ) (a b : F) : Prop where
  coeff : v.Bound b 0
  err : v.Bound (a-s.ρ^n*b) (s.ε-n*s.w)

namespace Lead

theorem same (s : Scale v) (h : v.Bound b 0) : Lead s 0 b b :=
  ⟨h,by rw [pow_zero,one_mul,sub_self]; exact v.zero _⟩

theorem num (s : Scale v) (i : ℕ) [i.AtLeastTwo] :
    Lead s 0 (OfNat.ofNat i) (OfNat.ofNat i) := same s (v.num i).bound

theorem low (h : v.Bound a (s.ε-n*s.w)) : Lead s n a 0 :=
  ⟨v.zero _,by rwa [mul_zero,sub_zero]⟩

theorem bound (h : Lead s n a b) : v.Bound a (-(n:ℚ)*s.w) := by
  rw [← sub_add_cancel a (s.ρ^n*b)]
  exact (h.err.mono (by linarith [s.pos])).add
    ((((s.pole.pow n).bound.mul h.coeff)).mono (by linarith))

theorem lift (h : Lead s n a b) : Lead s (n+1) a 0 := by
  apply low
  apply h.bound.mono
  push_cast
  linarith [s.gap]

theorem add (h : Lead s n a b) (k : Lead s n c d) : Lead s n (a+c) (b+d) := by
  refine ⟨h.coeff.add k.coeff,?_⟩
  rw [mul_add,add_sub_add_comm]
  exact h.err.add k.err

theorem sub (h : Lead s n a b) (k : Lead s n c d) : Lead s n (a-c) (b-d) := by
  refine ⟨h.coeff.sub k.coeff,?_⟩
  rw [mul_sub,sub_sub_sub_comm]
  exact h.err.sub k.err

theorem neg (h : Lead s n a b) : Lead s n (-a) (-b) := by
  refine ⟨h.coeff.neg,?_⟩
  rw [show -a - s.ρ^n*(-b) = -(a-s.ρ^n*b) by ring]
  exact h.err.neg

theorem mul (h : Lead s n a b) (k : Lead s m c d) : Lead s (n+m) (a*c) (b*d) := by
  refine ⟨(h.coeff.mul k.coeff).mono (by norm_num),?_⟩
  rw [show a*c-s.ρ^(n+m)*(b*d) =
      (a-s.ρ^n*b)*c+(s.ρ^n*b)*(c-s.ρ^m*d) by rw [pow_add]; ring]
  push_cast
  exact ((h.err.mul k.bound).mono (by linarith)).add
    ((((s.pole.pow n).bound.mul h.coeff).mul k.err).mono (by linarith))

theorem sq (h : Lead s n a b) : Lead s (n+n) (a^2) (b^2) := by
  simpa only [pow_two] using h.mul h

theorem div (h : Lead s n a b) (hc : v.Exact c 0) : Lead s n (a/c) (b/c) := by
  refine ⟨(h.coeff.div hc).mono (by norm_num),?_⟩
  rw [← mul_div_assoc,← sub_div]
  exact (h.err.div hc).mono (by linarith)

theorem frac (h : Lead s n a b) (i : ℕ) [i.AtLeastTwo] :
    Lead s n (a/OfNat.ofNat i) (b/OfNat.ofNat i) := h.div (v.num i)

theorem replace (h : Lead s n a b) (ha : a = c) (hb : b = d) : Lead s n c d :=
  ha ▸ hb ▸ h

theorem detect (h : Lead s n a b) (ha : v.Bound a (s.ε-n*s.w)) :
    v.Bound b s.ε := by
  have r := ha.sub h.err
  rw [sub_sub_cancel] at r
  have t := r.div (s.pole.pow n)
  rw [mul_div_cancel_left₀ _ (pow_ne_zero n s.pole.ne)] at t
  exact t.mono (by linarith)

end Lead

end Joint

end

end QS.RankTransverse.V
