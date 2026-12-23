module

public import QS.Lib.ClockEndBalanceSlowCode
public import QS.Lib.ClockEndBalanceRatesOrigin
public import QS.Lib.ClockEndBalanceSignature
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Read the two profile equations on the 2/3 branch. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Rates.SlowCase

open ActiveClock Slice.Lift Cap.Boundary Envelope Cert RowLift

noncomputable section

variable {u : Curve} {w : EndPlace u} {t : ℂ}

structure Limit (w : EndPlace u) (t : ℂ) : Prop where
  signed : Signed w 1
  index : w.index u.k = 2/3
  spin : AtValue w (u.Y/u.k) t
  value : t^2 = -1
  pair : Pair w u.k 0 0

namespace Limit

variable (h : Limit w t)
include h

theorem absent : ¬ u.present 2 2 :=
  h.pair.absent rfl (by rw [h.index]; norm_num)

theorem fit : (rapid w 1 t 0 0).Fits w := fast_point h.signed h.spin h.pair

theorem delta : u.Δ + Complex.I*u.B = 3/2 := by
  let z := rapid w 1 t 0 0
  have hv : z.profile u₁ := (Point.fast_rows h.fit rfl).1
  have h₀ : z.env 27 - z.env 25 = u.Δ := rfl
  have h₁ : z.env 26 = u.B := rfl
  rw [← h₀]
  simp only [Point.profile,u₁,u₀,Form.sum,Form.sq,Form.prod,Form.val,neg,z.j_val,z.s_val,z.r_val,
    z.a_val,z.t_val,h₁] at hv
  have hr : (z.r:ℂ) = 2/3 := by change (w.index u.k:ℂ) = _; rw [h.index]; push_cast; rfl
  have ht : z.t*z.t = -1 := by rw [← pow_two]; exact h.value
  rw [hr,ht,show z.s = 1 from rfl,show z.a = 0 from rfl] at hv
  push_cast at hv
  linear_combination -hv/6

theorem real_delta : u.B = 0 ∧ u.Δ = 3/2 := by
  have hc := congrArg (starRingEnd ℂ) h.delta
  have hd : u.Δ-Complex.I*u.B = 3/2 := by
    simpa [Δ,B,sub_eq_add_neg,map_ofNat] using hc
  refine ⟨?_,by linear_combination (h.delta+hd)/2⟩
  exact (mul_eq_zero.mp (show Complex.I*u.B = 0 by linear_combination (h.delta-hd)/2)).resolve_left
    Complex.I_ne_zero

open Packed in
theorem valid (j : Rule) (hj : j ∈ laws) : j.Holds (rapid w 1 t 0 0).env := by
  let z := rapid w 1 t 0 0
  have h₀ : nilSlot.val z.env = 0 := by simp [nilSlot,Form.val]
  rcases List.mem_append.mp hj with he|he
  swap
  · exact z.elem _ he
  have hh : j = da ∨ j = db ∨ j = dc ∨ j = dd ∨ j = dt ∨ j = ds ∨ j = dr := by simpa using he
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · change Gives z.env (asPacked nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← h₀]
    exact embed z.env _
  · change Gives z.env (asPacked nilSlot) (((1:ℤ):ℂ)*(0*1))
    rw [zero_mul,mul_zero,← h₀]
    exact embed z.env _
  · change Gives z.env (asPacked nilSlot) (((1:ℤ):ℂ)*(u.B*1))
    rw [h.real_delta.1,zero_mul,mul_zero,← h₀]
    exact embed z.env _
  · change Gives z.env (asPacked profile) (((2:ℤ):ℂ)*(z.env 25*1))
    convert embed z.env profile using 1
    simp only [profile,Form.val]
    push_cast
    have hd : z.env 27-z.env 25 = 3/2 := h.real_delta.2
    linear_combination -2*hd
  · change Gives z.env (const (-1)) (((1:ℤ):ℂ)*(t*(t*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,h.value]
    simpa using num z.env (-1)
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(((1:ℚ):ℂ)*1))
    rw [Rat.cast_one,one_mul,mul_one]
    exact num z.env 1
  · change Gives z.env (const 2) (((3:ℤ):ℂ)*((w.index u.k:ℂ)*1))
    convert num z.env 2 using 1
    rw [h.index]
    norm_num

theorem signature
    (hm : w.small (Slice.scale u 2 (eval (jetVars u.d u.s) Middle.tail))) :
    u.Signature (3/2) (7/2) := by
  let z := rapid w 1 t 0 0
  have hs := Point.fast h.fit rfl
  have hm' : eval z.jets Middle.tail = eval (jetVars u.d u.s) Middle.tail :=
    z.masked_value _ (by decide +kernel)
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp checked
  have he := hs.row h.signed.hk hb
  rw [hm'] at he
  have hz : AtValue w (Slice.scale u 2 (eval (jetVars u.d u.s) Middle.tail)) 0 := by
    rwa [AtValue,map_zero,sub_zero]
  have h₀ : (Cap.plug Chart.fast.src mid.wt 2 Middle.tail).val z.env = 0 := he.unique hz
  have hh := ((Packed.num z.env 2916).mul (embed z.env
    (Cap.plug Chart.fast.src mid.wt 2 Middle.tail))).rewriteAll h.valid
  have hh' := hh.checked (embed z.env out) hc
  rw [h₀,mul_zero,eq_comm] at hh'
  have h₁ : z.env 29 = u.C₂₁ := rfl
  have h₂ : z.env 28-z.env 30 = u.C₀ := rfl
  have hn : z.env 2 ≠ 0 := u.nn
  have hf : u.C₀-Complex.I*u.C₂₁ = 7/2 := by
    rw [← h₂]
    simp only [out,Form.prod,Form.sum,Form.sq,Form.val,z.j_val,h₁,Slice.Lift.n] at hh'
    push_cast at hh'
    have hm₂ := (mul_eq_zero.mp ((mul_eq_zero.mp hh').resolve_left (by norm_num))).resolve_left
      (mul_ne_zero hn hn)
    linear_combination hm₂/144
  exact u.real_signature (3/2) (7/2) (by push_cast; exact h.delta) (by push_cast; exact hf) |>
    fun hs => by push_cast at hs; exact hs

end Limit

end

end QS.ClockCurve.Curve.Rates.SlowCase
