module

public import QS.Lib.ClockEndBalanceSlowLinearInput
public import QS.Lib.ClockEndBalanceSlowLinearTest
public import QS.Lib.ClockEndBalanceSlowRational
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Interpret the variation identities over the actual coefficient
field of the curve. -/

public section

namespace QS.ClockCurve.Curve.Rates.SlowCase.Linear.Fit

open ActiveClock Slice.Lift Cap.Boundary Envelope Cert

variable {u : Curve} {w : EndPlace u} {f : Grid w} {t a b x : ℂ} (h : Fit f t a b x)
include h

open Packed in
theorem valid (j : Rule) (hj : j ∈ basic) : j.Holds (env f t a b x) := by
  let X := env f t a b x
  rcases List.mem_append.mp hj with he|hj
  · have hh : j = rc₀ ∨ j = rc₁ := by simpa using he
    have hp := h.base.slow_signature
    rcases hh with rfl|rfl
    · change Gives X (asPacked _) (((2:ℤ):ℂ)*(X 28*1))
      convert embed X (Form.plus (.times (.num 2) (.v 30)) (.num 7)) using 1
      have hc : X 28-X 30 = 7/2 := hp.2.2.2
      simp only [Form.val]
      push_cast
      linear_combination 2*hc
    · have h₀ : nilSlot.val X = 0 := by simp [nilSlot,Form.val]
      change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(u.C₂₁*1))
      rw [hp.2.1,zero_mul,mul_zero,← h₀]
      exact embed X _
  have h₀ : nilSlot.val X = 0 := by simp [nilSlot,Form.val]
  rcases List.mem_append.mp hj with he|he
  swap
  · have he' : j = rn ∨ j = rj := by simpa [elementary] using he
    rcases he' with rfl | rfl
    · change Gives X (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
      rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
      exact num X 1
    · change Gives X (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
      rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
      simpa only [Int.cast_neg,Int.cast_one] using num X (-1)
  have hh : j = da ∨ j = db ∨ j = dc ∨ j = dd ∨ j = dt ∨ j = ds ∨ j = dr := by simpa using he
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← h₀]
    exact embed X _
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← h₀]
    exact embed X _
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(u.B*1))
    rw [h.base.real_delta.1,zero_mul,mul_zero,← h₀]
    exact embed X _
  · change Gives X (asPacked profile) (((2:ℤ):ℂ)*(X 25*1))
    convert embed X profile using 1
    simp only [profile,Form.val]
    push_cast
    have hd : X 27-X 25 = 3/2 := h.base.real_delta.2
    linear_combination -2*hd
  · change Gives X (const (-1)) (((1:ℤ):ℂ)*(t*(t*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,h.base.value]
    simpa using num X (-1)
  · change Gives X (const 1) (((1:ℤ):ℂ)*(((1:ℚ):ℂ)*1))
    rw [Rat.cast_one,one_mul,mul_one]
    exact num X 1
  · change Gives X (const 2) (((3:ℤ):ℂ)*((w.index u.k:ℂ)*1))
    convert num X 2 using 1
    rw [h.base.index]
    norm_num

open Packed in
theorem special (hl : w.index f.e = -1/3) (hs : System (w.index f.e) a b x)
    (j : Rule) (hj : j ∈ firstRules) : j.Holds (env f t a b x) := by
  let X := env f t a b x
  rcases List.mem_append.mp hj with he|he
  · exact h.valid _ he
  have hh : j = specialL ∨ j = specialA ∨ j = specialB := by simpa using he
  rcases hh with rfl|rfl|rfl
  · change Gives X (const (-1)) (((3:ℤ):ℂ)*((w.index f.e:ℂ)*1))
    convert num X (-1) using 1
    rw [hl]
    norm_num
  · change Gives X (asPacked (.times (.num (-5)) Linear.U)) (((66:ℤ):ℂ)*(a*1))
    rw [mul_one,Int.cast_ofNat,(hs.special hl).1]
    simpa only [Form.val,Int.cast_neg,Int.cast_ofNat,show Linear.U.val X = x from rfl] using embed X (.times (.num (-5)) Linear.U)
  · change Gives X (asPacked (.times (.num (-3)) Linear.U)) (((22:ℤ):ℂ)*(b*1))
    rw [mul_one,Int.cast_ofNat,(hs.special hl).2]
    simpa only [Form.val,Int.cast_neg,Int.cast_ofNat,show Linear.U.val X = x from rfl] using embed X (.times (.num (-3)) Linear.U)

theorem read {d k : ℤ} {l : CPoly} {rs : List Packed.Rule} {g : Form} {v r : ℂ}
    (hc : check d l k rs g = true) (hr : ∀ j ∈ rs, j.Holds (env f t a b x))
    (he : f.Has (Slice.scale u d (eval (rapid w 1 t 0 0).jets l)) v r) :
    g.val (env f t a b x) = (k:ℂ)*r := by
  obtain ⟨ho,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ho
  let X := env f t a b x
  let z := Layer.reduce p mid.wt d l
  have hi : f.Has _ (Packed.val X z.hi) (Packed.val X z.lo) := h.input.row hb hp
  have hv : Packed.Gives X z.lo (Packed.val X z.lo) := fun _ => rfl
  have hh := ((Packed.num X k).mul hv).rewriteAll hr
  have hu := hh.checked (embed X g) hc
  rw [hi.unique he] at hu
  exact hu.symm

theorem system : System (w.index f.e) a b x := by
  let z := rapid w 1 t 0 0
  let X := env f t a b x
  have h₀ : f.Has 0 0 0 := by simpa using f.const 0
  have hq := h.read (v := 0) (r := 0) checkedQ h.valid (by rw [z.q_zero,Slice.scale,zero_mul]; exact h₀)
  have hc := h.read (v := 0) (r := 0) checkedC h.valid (by rw [z.c_zero,Slice.scale,zero_mul]; exact h₀)
  have hn : X 2 ≠ 0 := u.nn
  have ht : X 44 ≠ 0 := by
    change t ≠ 0
    intro e
    have hh := h.base.value
    rw [e] at hh
    norm_num at hh
  have hq' : q.val X = 0 := by
    simpa [Form.prod,Form.val,Form.sq,Slice.Lift.n,← show X = env f t a b x from rfl,hn] using hq
  have hc' : col.val X = 0 := by
    simpa [Form.prod,Form.val,Form.sq,Slice.Lift.n,Cap.Boundary.T,← show X = env f t a b x from rfl,
      hn,ht] using hc
  simp only [q,col,Form.sum,Form.prod,Form.sq,Form.val,Linear.A,Linear.B,Linear.L,Linear.U,
    show X 50 = a from rfl,show X 51 = b from rfl,show X 48 = x from rfl,
    show X 49 = w.index f.e from rfl] at hq' hc'
  push_cast at hq' hc'
  exact ⟨by linear_combination hq',by linear_combination hc'⟩

end QS.ClockCurve.Curve.Rates.SlowCase.Linear.Fit
