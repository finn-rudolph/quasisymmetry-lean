module

public import QS.Lib.ClockLeadingMatchSlots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The rewrite hypotheses are all consequences of the lower rows
or the matching orders. In particular no division by the limiting
value of a spin pivot is needed. -/

public section

namespace QS.ClockCurve.Curve.LeadingMatch.Data

open ActiveClock Packed RowLift Slice.Lift Rates Cap.Boundary

variable {u : Curve} {w : EndPlace u} {s : ℚ} {t a l m : ℂ} {fast : Bool}
  (f : Data w fast s t a l m)
include f

private theorem profile :
    6 * env w fast s t a l m 25 = (if fast then u₁ else u₀).val (env w fast s t a l m) := by
  cases fast
  · exact Point.q_bounded f.fit rfl
  · exact (Point.fast_rows f.fit rfl).1

private theorem preliminary (r : Rule) (hr : r = prof (if fast then u₁ else u₀) ∨
    r = Rates.sign ∨ r ∈ elementary) : r.Holds (env w fast s t a l m) := by
  let X := env w fast s t a l m
  rcases hr with rfl|rfl|hr
  · let y := if fast then u₁ else u₀
    change Gives X (asPacked y) (((6:ℤ):ℂ)*(X 25*1))
    rw [mul_one,Int.cast_ofNat,f.profile]
    exact embed X y
  · change Gives X (const 1) (((1:ℤ):ℂ)*((s:ℂ)*((s:ℂ)*1)))
    convert num X 1 using 1
    rcases (show s = 1 ∨ s = -1 from f.fit.signed.sign) with h|h <;> simp [h]
  have he : r = rn ∨ r = rj := by simpa [elementary] using hr
  rcases he with rfl|rfl
  · change Gives X (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
    exact num X 1
  · change Gives X (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num X (-1)

theorem valid (r : Rule) (hr : r ∈ rules fast) : r.Holds (env w fast s t a l m) := by
  let X := env w fast s t a l m
  by_cases hp : r = prof (if fast then u₁ else u₀) ∨ r = Rates.sign ∨ r ∈ elementary
  · exact f.preliminary r hp
  cases fast
  · have he : r = negA ∨ r = Stationary.halfA := by
      simp only [Bool.false_eq_true,ite_false,not_or] at hp
      simpa [rules,hp.1,hp.2.1,hp.2.2] using hr
    rcases he with rfl|rfl
    · change Gives X (asPacked (Slice.Lift.neg Cap.Boundary.A)) (((1:ℤ):ℂ)*((s:ℂ)*(a*1)))
      have hv : (s:ℂ)*a = -a := by
        by_cases ha : a = 0
        · rw [ha,mul_zero,neg_zero]
        rw [(f.half ha).1,Rat.cast_neg,Rat.cast_one,neg_one_mul]
      rw [mul_one,Int.cast_one,one_mul,hv]
      simpa only [Slice.Lift.neg,Form.val,Int.cast_neg,Int.cast_one,neg_one_mul,
        show Cap.Boundary.A.val X = a from rfl] using
        embed X (Slice.Lift.neg Cap.Boundary.A)
    · change Gives X (asPacked Cap.Boundary.A) (((2:ℤ):ℂ)*((w.index u.k:ℂ)*(a*1)))
      have hv : 2*(w.index u.k:ℂ)*a = a := by
        by_cases ha : a = 0
        · rw [ha,mul_zero]
        rw [show 2*(w.index u.k:ℂ) = 1 by exact_mod_cast (f.half ha).2,one_mul]
      rw [Int.cast_ofNat,mul_one,← mul_assoc,hv]
      exact embed X _
  · have he : r = zeroA ∨ r = spin := by
      simp only [ite_true,not_or] at hp
      simpa [rules,hp.1,hp.2.1,hp.2.2] using hr
    rcases he with rfl|rfl
    · change Gives X (raw []) (((1:ℤ):ℂ)*(a*1))
      rw [(f.first rfl).2,mul_one,mul_zero]
      exact fun _ => Cert.eval_nil _
    · let y := Form.sum [.num 4,Form.prod [.num (-9),R,Cap.Boundary.S]]
      change Gives X (asPacked y) (((2:ℤ):ℂ)*(t*(t*1)))
      have hv : y.val X = ((2:ℤ):ℂ)*(t*(t*1)) := by
        simp only [y,Form.sum,Form.prod,Form.val,show R.val X = (w.index u.k:ℂ) from rfl,
          show Cap.Boundary.S.val X = (s:ℂ) from rfl]
        push_cast
        linear_combination -f.rate rfl
      rw [← hv]
      exact embed X _

/-- At the three third matches the last term is zero. At negative
half speed it is essential and the two cubic amplitudes vanish. -/
theorem read (ht : test fast = true) :
    (1-3*(s:ℂ))*l + 9*(s-1)*m - 15*a = 0 := by
  let X := env w fast s t a l m
  have hk : w.o u.k < 0 := f.fit.signed.hk
  simp only [test,Bool.and_eq_true] at ht
  obtain ⟨⟨⟨h₁,h₂⟩,h₃⟩,hc⟩ := ht
  have ha := f.slots.equation hk h₁ (adjusted_zero u)
  have hn := f.slots.equation hk h₂ (fun _ => n_zero u)
  have hm := f.slots.equation hk h₃ (fun _ => m_zero u)
  dsimp only [raw] at hn hm
  have hz : (combine fast).val X = 0 := by
    simp only [combine,Form.sum,Form.prod,Form.val,X,ha,hn,hm,mul_zero,zero_add]
  have hh := ((num X 1152).mul (embed X (combine fast))).rewriteAll f.valid
  have he := hh.checked ((embed X (.times (.num 1152) target)).rewriteAll f.valid) hc
  rw [hz,mul_zero,Form.val,Form.val] at he
  have hv : target.val X = 0 := (mul_eq_zero.mp he.symm).resolve_left (by norm_num)
  simp only [target,Form.prod,Form.sum,Form.cube,Form.sq,Form.val,
    show Slice.Lift.n.val X = u.n from rfl,show Rates.U.val X = l from rfl,
    show Rates.V.val X = m from rfl,show Cap.Boundary.A.val X = a from rfl,
    show Cap.Boundary.S.val X = (s:ℂ) from rfl] at hv
  push_cast at hv
  apply mul_left_cancel₀ (pow_ne_zero 3 u.nn)
  linear_combination hv/24

end QS.ClockCurve.Curve.LeadingMatch.Data
