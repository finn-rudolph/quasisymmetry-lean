module

public import QS.Lib.ClockOrdinaryPoleDivergentData
public import QS.Lib.ClockOrdinaryPoleDivergentRoots
public import QS.Lib.ClockCurveExclusionReal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Use reality only on supported profile polynomials. The oscillators have arbitrary complex residues. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series.Divergent

open Eliminate
open scoped ComplexConjugate

variable {u : Curve} {v : Place} {h : OrdinaryPole u v} {r s t L : ℂ}

theorem r_imaginary (hr : r^2 = -3711/57904) : conj r = -r := by
  have hr' : r^2 = ((-3711/57904:ℝ):ℂ) := by push_cast; exact hr
  have hh := congrArg Complex.re hr'
  have hi := congrArg Complex.im hr'
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hh hi
  have h₁ : r.re * r.im = 0 := by linear_combination hi/2
  have h₂ : r.im ≠ 0 := by intro he; rw [he] at hh; nlinarith [sq_nonneg r.re]
  have h₃ := (mul_eq_zero.mp h₁).resolve_right h₂
  apply Complex.ext <;> simp [h₃]

theorem s_real (hs : s^2 = 119795/57904) : conj s = s := by
  have hs' : s^2 = ((119795/57904:ℝ):ℂ) := by push_cast; exact hs
  have hh := congrArg Complex.re hs'
  have hi := congrArg Complex.im hs'
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] at hh hi
  have h₁ : s.re * s.im = 0 := by linear_combination hi/2
  have h₂ : s.re ≠ 0 := by intro he; rw [he] at hh; nlinarith [sq_nonneg s.im]
  have h₃ := (mul_eq_zero.mp h₁).resolve_left h₂
  apply Complex.ext <;> simp [h₃]

theorem reality (w : Approx h r r s 6) (hr : r^2 = -3711/57904) (hs : s^2 = 119795/57904) :
    Reality (coordinates w) := by
  refine ⟨?_,r_imaginary hr,show r ≠ 0 by intro h₀; norm_num [h₀] at hr⟩
  intro i hi
  simp only [fixed,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact u.n_conj
  · change conj u.n⁻¹ = u.n⁻¹
    rw [map_inv₀,u.n_conj]
  · change conj u.Δ = u.Δ
    rw [Curve.Δ,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  · change conj u.W = u.W
    rw [Curve.W,map_mul,u.n_conj,Complex.conj_ofReal]
  · change conj ((u.n⁻¹)^4) = (u.n⁻¹)^4
    rw [map_pow,map_inv₀,u.n_conj]
  all_goals first | exact Complex.conj_ofReal _ | exact s_real hs

theorem log_real (hf : u.Coeff t L) :
    108*u.C₀ = 116*u.Δ^2+68*u.Δ+23-116*u.B^2 := by
  have he := hf.profile
  rw [g] at he
  have hv := congrArg (starRingEnd ℂ) he
  have hb : conj u.B = u.B := Complex.conj_ofReal _
  have hx : conj u.Δ = u.Δ := by rw [Curve.Δ,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  have hl : conj u.C₂₁ = u.C₂₁ := Complex.conj_ofReal _
  have hc : conj u.C₀ = u.C₀ := by rw [Curve.C₀,map_sub,Complex.conj_ofReal,Complex.conj_ofReal]
  simp only [map_sub,map_mul,map_add,map_pow,map_one,map_ofNat,map_div₀,map_neg,
    Complex.conj_I,hb,hx,hl,hc] at hv
  linear_combination 9*(he+hv) + 116*u.B^2*Complex.I_sq

theorem pi_eq (hd : u.d₀ = 177/4) (hp : piProfile u = 0) :
    16*u.C₂₁ = (169-48*u.Δ)*u.B := by
  unfold d₀ at hd
  unfold piProfile at hp
  unfold Curve.Δ
  linear_combination -4*hp + 4*u.B*hd

theorem base_ok (w : Approx h r r s 6) (hr : r^2 = -3711/57904) (hs : s^2 = 119795/57904) :
    Valid (coordinates w) basic := by
  intro e he
  simp only [basic,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · apply Integral.right
    change ((1:ℤ):ℂ) = ((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1))
    rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
  · exact r_ok hr
  exact u_ok hs

theorem final_ok (w : Approx h r r s 6) : Valid (coordinates w) finalRules := by
  intro e he
  simp only [finalRules,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl
  · apply Integral.right
    change (w.modes 20).coeff 0 / u.n^3*(u.n*u.n*u.n) =
      ((1:ℤ):ℂ)*((w.modes 20).coeff 0*1)
    rw [show u.n*u.n*u.n = u.n^3 by ring,div_mul_cancel₀ _ (pow_ne_zero _ u.nn),
      Int.cast_one,one_mul,mul_one]
  · apply Integral.right
    change ((1:ℤ):ℂ) = ((1:ℤ):ℂ)*(u.n*(u.n⁻¹*1))
    rw [mul_one,mul_inv_cancel₀ u.nn,mul_one]
  intro ho
  apply (Packed.var (coordinates w) 6 ho).trans
  change (u.n⁻¹)^4 = ((1:ℤ):ℂ)*(u.n⁻¹*(u.n⁻¹*(u.n⁻¹*(u.n⁻¹*1))))
  rw [Int.cast_one]
  ring

theorem initial_ok (w : Approx h r r s 6) (hd : u.d₀ = 177/4) (hp : piProfile u = 0)
    (hf : u.Coeff t L) : Valid (coordinates w) profiles := by
  intro e he
  simp only [profiles,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl
  · apply pp_ok
    rw [← hd]
    simp only [Code.d,Form.sum,Form.val,coordinates,PressureRowModel.vars,d₀]
    norm_num
    ring
  · apply Integral.right
    change (u.d.profiles.b 2 0:ℂ)+u.Δ = ((1:ℤ):ℂ)*((u.d.profiles.b 0 2:ℂ)*1)
    rw [Int.cast_one,Curve.Δ]
    ring
  · apply Integral.right
    change u.W*u.n⁻¹ = ((1:ℤ):ℂ)*((u.d.profiles.I₂:ℂ)*1)
    rw [Int.cast_one,Curve.W,mul_comm u.n,mul_assoc,mul_inv_cancel₀ u.nn,one_mul]
  · apply Integral.right
    change (((169:ℤ):ℂ)+((-48:ℤ):ℂ)*u.Δ)*u.B = ((16:ℤ):ℂ)*(u.C₂₁*1)
    push_cast
    linear_combination -(pi_eq hd hp)
  apply Integral.right
  change ((108:ℤ):ℂ)*(u.d.profiles.b 1 2:ℂ)+(((116:ℤ):ℂ)*(u.Δ*u.Δ) +
    (((68:ℤ):ℂ)*u.Δ + (((23:ℤ):ℂ)+((-116:ℤ):ℂ)*(u.B*u.B)))) =
    ((108:ℤ):ℂ)*((u.d.profiles.b 3 0:ℂ)*1)
  push_cast
  have hlog := log_real hf
  unfold Curve.C₀ at hlog
  linear_combination -hlog

end Series.Divergent

end

end QS.ClockCurve.Curve.OrdinaryPole
