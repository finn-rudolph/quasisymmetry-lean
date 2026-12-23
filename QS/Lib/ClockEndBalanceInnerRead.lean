module

public import QS.Lib.ClockEndBalanceInnerInput
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Read Q at the first possible variation. No earlier speed error
is possible. The normalized spin square therefore has nonzero residue. -/

public section

namespace QS.ClockCurve.Curve.Rates.Band.Fit

open ActiveClock Slice.Lift Cap.Boundary Envelope Cert SlowCase.Linear

variable {u : Curve} {w : EndPlace u} {f : Grid w} {a x j : ℂ} (h : Fit f a x j)
include h

open Packed in
theorem valid (r : Rule) (hr : r ∈ basic) : r.Holds (env f a x j) := by
  let X := env f a x j
  rcases List.mem_append.mp hr with ht|ht
  swap
  · have he : r = rn ∨ r = rj := by simpa [elementary] using ht
    rcases he with rfl|rfl
    · change Gives X (const 1) (((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1)))
      rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
      exact num X 1
    · change Gives X (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
      rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
      simpa only [Int.cast_neg,Int.cast_one] using num X (-1)
  have h₀ : nilSlot.val X = 0 := by simp [nilSlot,Form.val]
  have he : r = SlowCase.da ∨ r = SlowCase.dc ∨ r = setQ ∨ r = indexB ∨
      r = SlowCase.ds ∨ r = indexK ∨ r = indexY := by simpa using ht
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← h₀]
    exact embed X _
  · change Gives X (asPacked nilSlot) (((1:ℤ):ℂ)*(u.B*1))
    rw [h.fix.real_delta.1,zero_mul,mul_zero,← h₀]
    exact embed X _
  · change Gives X (asPacked profQ) (((4:ℤ):ℂ)*(X 25*1))
    convert embed X profQ using 1
    simp only [profQ,Form.val]
    push_cast
    have hd : X 27-X 25 = -1/4 := h.fix.real_delta.2
    linear_combination -4*hd
  · change Gives X (const 1) (((4:ℤ):ℂ)*(1/4*1))
    convert num X 1 using 1
    norm_num
  · change Gives X (const 1) (((1:ℤ):ℂ)*(((1:ℚ):ℂ)*1))
    rw [Rat.cast_one,one_mul,mul_one]
    exact num X 1
  · change Gives X (const 3) (((4:ℤ):ℂ)*((w.index u.k:ℂ)*1))
    convert num X 3 using 1
    rw [h.fix.hr]
    norm_num
  · change Gives X (const 1) (((2:ℤ):ℂ)*((w.index u.Y:ℂ)*1))
    convert num X 1 using 1
    rw [h.fix.hy]
    norm_num

theorem read {d : ℤ} {l : CPoly} {rs : List Packed.Rule} {g : Form}
    (hc : Band.check d l rs g = true) (hr : ∀ r ∈ rs, r.Holds (env f a x j)) :
    ∃ b, f.Has (Slice.scale u d (eval (rapid w 1 0 0 0).jets l)) b
      (g.val (env f a x j)/1048576) := by
  obtain ⟨ho,hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb,hp⟩ := Bool.and_eq_true_iff.mp ho
  let X := env f a x j
  let z := Parity.reduce tag mid.wt d l
  have hs := Point.fast h.fix.base.coupled.fit rfl
  have hi : f.Has (Slice.scale u d (eval (rapid w 1 0 0 0).jets l))
      (Packed.val X z.hi) (Packed.val X z.lo) := Parity.row h.frame h.slot hs hb hp
  have hv : Packed.Gives X z.lo (Packed.val X z.lo) := fun _ => rfl
  have hh := ((Packed.num X 1048576).mul hv).rewriteAll hr
  have hu := hh.checked (embed X g) hc
  refine ⟨Packed.val X z.hi,?_⟩
  rw [← hu]
  convert hi using 1
  norm_num

theorem q_equation : 4*a*(w.index f.e:ℂ)+12*a+10*j-5*x = 0 := by
  obtain ⟨_,hq⟩ := h.read leadingQ h.valid
  rw [Point.q_zero,Slice.scale,zero_mul] at hq
  have he := (div_eq_zero_iff.mp hq.coeffs.2).resolve_right (by norm_num)
  change q.val (env f a x j) = 0 at he
  simp only [q,Form.prod,Form.val,Form.sq,show Slice.Lift.n.val (env f a x j) = u.n from rfl,
    mul_eq_zero,Int.cast_neg,Int.cast_ofNat] at he
  have hz : targetQ.val (env f a x j) = 0 := by simpa [u.nn] using he
  simp only [targetQ,Form.sum,Form.prod,Form.val,show SlowCase.Linear.A.val (env f a x j) = a from rfl,
    show SlowCase.Linear.L.val (env f a x j) = w.index f.e from rfl,
    show SlowCase.Linear.U.val (env f a x j) = x from rfl,show J₂.val (env f a x j) = j from rfl] at hz
  push_cast at hz
  linear_combination hz

theorem nonzero : j ≠ 0 := by
  intro hj
  obtain ⟨hx,ha⟩ := h.change hj
  have hn : (w.index f.e:ℂ)+3 ≠ 0 := by
    exact_mod_cast (show w.index f.e + 3 ≠ 0 by linarith [h.min])
  have he := h.q_equation
  rw [hj,hx] at he
  exact mul_ne_zero ha hn (by linear_combination he/4)

theorem index : w.index f.e = -1/2 := by
  have he := (Place.small.unit h.gain h.nonzero).2
  rw [w.law.div (pow_ne_zero 2 h.fix.ne) f.nz,h.fix.order] at he
  rw [EndPlace.index,div_eq_iff w.pole.ne]
  linarith [h.fix.clock.1]

theorem speed_eq : 2*a = x-2*j := by
  have he := h.q_equation
  rw [h.index] at he
  push_cast at he
  linear_combination he/5

open Packed in
theorem laws (r : Rule) (hr : r ∈ pivot) : r.Holds (env f a x j) := by
  rcases List.mem_append.mp hr with he|he
  · exact h.valid _ he
  obtain rfl : r = halfL := by simpa using he
  let X := env f a x j
  change Gives X (const (-1)) (((2:ℤ):ℂ)*((w.index f.e:ℂ)*1))
  convert num X (-1) using 1
  rw [h.index]
  norm_num

open Packed in
theorem m_laws (r : Rule) (hr : r ∈ afterQ) : r.Holds (env f a x j) := by
  rcases List.mem_append.mp hr with he|he
  · exact h.laws _ he
  obtain rfl : r = speedM := by simpa using he
  let X := env f a x j
  change Gives X (asPacked _) (((2:ℤ):ℂ)*(a*1))
  convert embed X (.plus SlowCase.Linear.U (.times (.num (-2)) J₂)) using 1
  simp only [Form.val,show SlowCase.Linear.U.val X = x from rfl,show J₂.val X = j from rfl]
  push_cast
  linear_combination h.speed_eq

end QS.ClockCurve.Curve.Rates.Band.Fit
