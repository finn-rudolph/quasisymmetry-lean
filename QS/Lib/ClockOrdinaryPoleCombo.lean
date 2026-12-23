module

public import QS.Lib.ClockOrdinaryPoleSignedBound
public import QS.Lib.ClockOrdinaryPoleComboCode
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The removed term in M is a unit times k²/P after division
by P⁴, unless the profile vanishes. Thus it can contribute a nonzero
residue only when b = 2. At precisely that slope its multiplier is zero. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Signed.Combo

open UnitPlace (component values)
open Slice Packed

variable {u : Curve} {v : Place} {y j s : ℂ}

/-- The signed substitution also works for a row with a nonzero right side. -/
theorem signed {l : CPoly} (u : Curve) (hj : j^2 = -1) (hc : UnitPlace.goodRow true l = true) :
    eval (values u j (component u j)) (signedRow l) = eval (jetVars u.d u.s) l := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hl,ho⟩ := Bool.and_eq_true_iff.mp ha
  have hl' : orAll l < 256^39 := by simpa only [Nat.blt_eq] using hl
  have he : eval (UnitPlace.extended u j) l = eval (jetVars u.d u.s) l := by
    refine eval_match ?_
    intro i hi
    have hlt : i < 39 := by
      by_contra! h
      have hh := hl'.trans_le (Nat.pow_le_pow_right (by decide) h)
      exact hi (by simp [digit,Nat.div_eq_of_lt hh])
    rw [UnitPlace.extended,ite_eq_left hlt]
  refine (eval_match ?_).trans ((UnitPlace.signed_eval u hj l ho).trans he)
  intro i hi
  rw [values,ite_eq_right]
  · rfl
  · intro h
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h.1
    exact hi (Nat.eq_of_beq_eq_true (List.all_eq_true.mp (show (List.range 7).all
      (fun i => Nat.beq (digit (orAll (UnitPlace.useRow true l).terms) (12+i)) 0) = true from hb)
        n (List.mem_range.mpr (by omega))))

def coeff (u : Curve) := -9*u.n⁻¹*piProfile u

theorem reduced (u : Curve) :
    eval (jetVars u.d u.s) Code.lowM / u.P^4 = c (coeff u)*(u.x/u.P)^3*target u := by
  have he : jetVars u.d u.s 3 = c u.n⁻¹ := by
    change Pressure.taylorAt (fun _ => u.d.profiles.n⁻¹) _ = _
    rw [taylor_const,Complex.ofReal_inv]
    rfl
  rw [Code.lowM,eval_addP,eval_negP,u.four_rows.1.m,Form.eval_code _ Code.piRaw (by decide +kernel)]
  simp only [Code.piRaw,Form.prod,Form.sq,Form.cube,Form.val,Code.pi_mem,he,
    show jetVars u.d u.s 0 = u.k from rfl,show jetVars u.d u.s 4 = u.x from rfl,
    coeff,map_mul,map_neg,map_ofNat,target]
  push_cast
  ring

variable (h : Scale u v (slope u v) y j (target u) s 1 (2-(slope u v:ℂ)))

def Z (u : Curve) (v : Place) (j s : ℂ) (z : ℕ → ℂ) :=
  Scale.env u v (slope u v) j s 1 (2-(slope u v:ℂ)) z

theorem slot_eq (z : ℕ → ℂ) (i : ℕ) :
    (p i).val (Z u v j s z) = (slot Row.x Code.a i).val (Z u v j s z) := by
  have ha : a.val (Z u v j s z) = Code.a.val (Z u v j s z) := by
    change ((2:ℤ):ℂ) + ((-1:ℤ):ℂ)*(slope u v:ℂ) = 2-(slope u v:ℂ)
    push_cast
    ring
  have hb : Code.b.val (Z u v j s z) = Row.x.val (Z u v j s z) := rfl
  unfold p slot
  split_ifs <;> simp only [Form.val,Code.jump_val,ha,hb]

include h

theorem input (z : ℕ → ℂ) (hz : ∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (z i)) :
    Input v h.frame (values u j (component u j)) (Z u v j s z) p (Form.num 1) := by
  have hh := h.input z hz
  refine ⟨hh.hk,hh.ha,hh.ht,?_,?_⟩
  · rw [Form.val,Int.cast_one]
    exact h.ratio
  intro i hi
  rw [slot_eq]
  exact hh.slots i hi

theorem killed {m₀ : ℂ} (hm : Near v (c (coeff u)*(u.x/u.P)^3*target u) m₀) :
    (2-(slope u v:ℂ))*m₀ = 0 := by
  by_cases hn : m₀ = 0
  · rw [hn,mul_zero]
  have hu := Place.small.unit hm hn
  have hc : coeff u ≠ 0 := by
    intro ht
    apply hu.1
    rw [ht,map_zero,zero_mul,zero_mul]
  have hx : Near v (u.x/u.P) (slope u v) := Chart.X h.chart
  have hb : (slope u v:ℂ) ≠ 0 := by exact_mod_cast (Chart.toOrdinaryPole h.chart).positive.ne'
  have hf := Place.small.unit ((Near.const v (coeff u)).mul (power hx 3))
    (mul_ne_zero hc (pow_ne_zero _ hb))
  have ho := hu.2
  rw [v.law.mul _ _ hf.1 (target_ne u),hf.2,zero_add] at ho
  have hh : 2 - slope u v = 0 := by rw [← h.toState.order,rate,ho,zero_div]
  rw [show 2-(slope u v:ℂ) = 0 by exact_mod_cast hh,zero_mul]


theorem vanish (hc : checks = true) (z : ℕ → ℂ)
    (hz : ∀ i, 19 ≤ i → i < 39 → Near v (jetVars u.d u.s i) (z i)) :
    rhs.val (Z u v j s z) = 0 := by
  obtain ⟨hm,hn⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hc).1
  have hh := input h z hz
  have hm' := hh.face (Bool.and_eq_true_iff.mp hm).2
  have hn' := hh.face (Bool.and_eq_true_iff.mp hn).2
  rw [signed u h.root (Bool.and_eq_true_iff.mp hn).1,u.four_rows.2,zero_div] at hn'
  rw [signed u h.root (Bool.and_eq_true_iff.mp hm).1,
    show h.frame.unit (-2,5,1) = u.P^4 by
      simp only [Frame.unit,Scale.frame,target,zpow_neg,zpow_ofNat]
      have hn := u.nk
      have hp := nP u
      field_simp,reduced] at hm'
  have hnz : n.val (Z u v j s z) = 0 := hn'.eq (Near.zero.mpr (Or.inl rfl))
  have ha : a.val (Z u v j s z) * m.val (Z u v j s z) = 0 := by
    rw [show a.val (Z u v j s z) = 2-(slope u v:ℂ) by
      change ((2:ℤ):ℂ) + ((-1:ℤ):ℂ)*(slope u v:ℂ) = _
      push_cast
      ring]
    exact killed h hm'
  rw [← eq _ hc,lhs,Form.val,hnz]
  simp only [Form.prod,Form.val,ha,mul_zero,zero_add]

def poly (b d g : ℂ) :=
  d*(-2040*b^5-4386*b^4-1424*b^3+592*b^2)+
  g*(-85488*b^5-64248*b^4+24992*b^3-1088*b^2-6400*b+6144)+
  7680*b^5+25320*b^4+22184*b^3+3712*b^2+704*b+1536

theorem third (hc : checks = true) :
    poly (slope u v) u.d₀ (2*(1+(slope u v:ℂ))*s) = 0 := by
  obtain ⟨z,hz,hh⟩ := (Chart.toOrdinaryPole h.chart).tails
  have he := vanish h hc z hz
  have hd : Code.d.val (Z u v j s z) = u.d₀ := Values.d_val z hh
  simp only [rhs,g,b4,b5,Form.sum,Form.prod,Form.sq,Form.cube,Form.val,hd] at he
  rw [← he]
  simp only [Code.b,Code.Y,Form.val,Z,Scale.env,Values.env,poly]
  norm_num
  ring

omit h in
theorem impossible {t : ℚ} (ht : 0 < t) (d g : ℂ)
    (h₁ : let b : ℂ := t
          b*d - 4*b - 4 + (-4*b-16)*g = 0)
    (h₂ : let b : ℂ := t
          3*b^2*d - 7*b^2 + 4*b + 8 + (-76*b^2-32*b+32)*g = 0)
    (h₃ : poly t d g = 0) : False := by
  let b : ℂ := t
  unfold poly at h₃
  have he : 432*b^3*(3*b+2)*(5*b+2)*(7*b+4)*(11*b^2+28*b+8) = 0 := by
    dsimp [b]
    linear_combination
      -16*(t:ℂ)^2*(25719*(t:ℂ)^5+36960*(t:ℂ)^4+6770*(t:ℂ)^3-8532*(t:ℂ)^2-2832*t+32)*h₁
      + 48*(t:ℂ)*(1951*(t:ℂ)^5+2384*(t:ℂ)^4+1060*(t:ℂ)^3+448*(t:ℂ)^2-64*t-128)*h₂
      - 16*(t:ℂ)*(4*(t:ℂ)^2-t-2)*h₃
  dsimp [b] at he
  exact (by positivity : 0 < 432*t^3*(3*t+2)*(5*t+2)*(7*t+4)*(11*t^2+28*t+8)).ne'
    (by exact_mod_cast he)

theorem tilted_false (hc : Row.checks = true) (hd : checks = true) : False := by
  have hp := (Chart.toOrdinaryPole h.chart).positive
  apply impossible hp _ _ _ _ (third h hd)
  · apply mul_left_cancel₀ (show (slope u v:ℂ) ≠ 0 by exact_mod_cast hp.ne')
    linear_combination h.q hc
  · apply mul_left_cancel₀ (show (slope u v:ℂ) + 1 ≠ 0 by
      exact_mod_cast (by positivity : 0 < slope u v+1).ne')
    linear_combination -(h.cRow hc)/6

end Signed.Combo

variable {u : Curve} {v : Place}

theorem middle (h : OrdinaryPole u v) (hc : Signed.Row.checks = true)
    (hd : Signed.Combo.checks = true) : ∃ x r y, Middle u v x r y := by
  rcases h.charts with hh|⟨x,y,hg⟩
  · exact hh
  obtain ⟨j,hj⟩ := Signed.sign hg
  obtain ⟨s,hs⟩ := hj.scale hc
  exfalso
  rcases h.residue_x (Chart.X hg) with hx|hx
  · change x = 0 at hx
    subst x
    exact Signed.bounded_false hs hc
  change x = _ at hx
  subst x
  exact Signed.Combo.tilted_false hs hc hd

end

end QS.ClockCurve.Curve.OrdinaryPole
