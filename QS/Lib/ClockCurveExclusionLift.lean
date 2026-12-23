module

public import QS.Lib.ClockCurveExclusionLiftData
public import QS.Lib.ClockCurveExclusionLiftCheck
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Soundness of the four weighted comparisons. The only polynomial
rewrite rules are i², n n⁻¹, the two profile identities and previously
solved oscillator coefficients. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift

open ActiveClock Packed RowLift

theorem embed (X : ℕ → ℂ) (f : Form) : Gives X (asPacked f) (f.val X) :=
  fun h => Form.eval_code _ _ h

namespace Coords

variable (z : Coords)

theorem elem (j : Packed.Rule) (hj : j ∈ elementary) : j.Holds z.env := by
  have he : j = rn ∨ j = rj := by simpa [elementary] using hj
  rcases he with rfl | rfl
  · change Gives z.env (const 1) (((1:ℤ):ℂ)*(z.u.n*(z.u.n⁻¹*1)))
    rw [mul_one,mul_inv_cancel₀ z.u.nn,mul_one]
    exact num z.env 1
  · change Gives z.env (const (-1)) (((1:ℤ):ℂ)*(Complex.I*(Complex.I*1)))
    rw [mul_one,Int.cast_one,one_mul,← pow_two,Complex.I_sq]
    simpa only [Int.cast_neg,Int.cast_one] using num z.env (-1)

theorem checked {w : EndPlace z.u} (hi : Input (standard w) z.env data (jetVars z.u.d z.u.s))
    {d : ℤ} {l : Cert.CPoly} {rules : List Packed.Rule} {goal : Form}
    (hh : Lift.check d l rules goal = true)
    (hr : ∀ r ∈ rules, r.Holds z.env) (he : Cert.eval (jetVars z.u.d z.u.s) l = 0) :
    goal.val z.env = 0 := by
  obtain ⟨hv,hc⟩ := Bool.and_eq_true_iff.mp hh
  have h₁ : Gives z.env (reduce true data d l).lo 0 := fun _ => (hi.both hv he).2
  have h₂ := embed z.env goal
  have h₃ := ((num z.env 24).mul h₁).rewriteAll
    (rs := rules ++ elementary) (by
      intro r h
      exact (List.mem_append.mp h).elim (hr r) (z.elem r))
  have h₄ := ((num z.env 24).mul h₂).rewriteAll (rs := [] ++ elementary) z.elem
  exact (mul_left_cancel₀ (by norm_num : ((24:ℤ):ℂ) ≠ 0) (h₃.checked h₄ hc)).symm

theorem D_val : D.val z.env = z.u.D₀ := by
  simp only [D,J,Form.sum,Form.val]
  push_cast
  change Complex.I*z.u.B+(2*(z.u.d.profiles.b 0 2:ℂ)+z.u.d.profiles.pp) = _
  rw [D₀,Curve.B]
  ring

theorem A_val (ht : z.t^2 = z.u.g) : A.val z.env = z.u.first z.L := by
  simp only [A,z.D_val,g,Form.sq,Form.sum,Form.val]
  push_cast
  change (2*(z.t*z.t)+1)*z.L+(-2*z.u.D₀+(-9*(z.t*z.t) + -1)) = _
  rw [Curve.first,← ht]
  ring

theorem B_val (ht : z.t^2 = z.u.g) : Lift.B.val z.env = z.u.second := by
  simp only [Lift.B,g,Form.sq,Form.sum,Form.val,z.D_val]
  push_cast
  change (1 + -2*(z.t*z.t))*z.u.D₀ +
    (-6*(z.t*z.t*(z.t*z.t))+4*(z.t*z.t)) = _
  rw [Curve.second,← ht]
  ring

theorem M_val (ht : z.t^2 = z.u.g) : M.val z.env = z.u.correction z.L := by
  have h₀ : g.val z.env = z.u.g := (pow_two _).symm.trans ht
  simp only [M,Form.sum,Form.prod,Form.sq,Form.val,h₀,z.D_val]
  push_cast
  change 6*((2*z.u.g + -1)*((z.u.g+1)*z.L)) +
    ((45*z.u.g+9)*z.u.D₀+(106*(z.u.g*z.u.g)+(-34*z.u.g+(4+
      (-36*((z.u.g+1)*(z.u.n*z.u.d.profiles.I₂))+18*z.u.d.profiles.pp))))) = _
  rw [Curve.correction,Curve.W]
  ring

end Coords

end QS.ClockCurve.Curve.Slice.Lift

end

/-! Rewrite rules at a full-speed logarithmic pole. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Coords

open ActiveClock Form

variable (z : Coords) (ht : z.t^2 = z.u.g)
variable (hp : 6*(z.u.C₀-Complex.I*z.u.C₂₁) = 58*z.u.g^2+8*z.u.g+1)

include ht in
theorem rule_b : rb.Holds z.env := by
  have hg : g.val z.env = z.u.g := (pow_two _).symm.trans ht
  unfold Packed.Rule.Holds rb
  convert embed z.env
    (sum [times (num 2) (v 27),num 1,times (num 6) g,prod [num 2,J,v 26]]) using 1
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sum,prod,Form.val,hg]
  push_cast
  change 2*(z.u.d.profiles.b 2 0:ℂ) = 2*(z.u.d.profiles.b 0 2:ℂ)+
    (1+(6*z.u.g+2*(Complex.I*z.u.B)))
  have hh := z.u.Δ_eq
  unfold Curve.Δ at hh
  linear_combination -2*hh

include ht hp in
theorem rule_c : rc.Holds z.env := by
  have hg : g.val z.env = z.u.g := (pow_two _).symm.trans ht
  unfold Packed.Rule.Holds rc
  convert embed z.env (sum [times (num 6) (v 30),prod [num 6,J,v 29],
    times (num 58) (sq g),times (num 8) g,num 1]) using 1
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    sum,prod,Form.sq,Form.val,hg]
  push_cast
  change 6*(z.u.d.profiles.b 3 0:ℂ) = 6*(z.u.d.profiles.b 1 2:ℂ)+
    (6*(Complex.I*z.u.C₂₁)+(58*(z.u.g*z.u.g)+(8*z.u.g+1)))
  unfold Curve.C₀ at hp
  linear_combination hp

include ht hp in
theorem fixed : ∀ rule ∈ profile, rule.Holds z.env := by
  intro rule he
  have hh : rule = rc ∨ rule = rb := by simpa [profile] using he
  rcases hh with rfl | rfl
  · exact z.rule_c ht hp
  · exact z.rule_b ht

include ht in
theorem rule_a (ha : z.lead 1 1 = 2*Complex.I*z.t*z.u.first z.L) :
    ra.Holds z.env := by
  change Packed.Gives z.env (asPacked (prod [num 2,J,Lift.t,A])) (((1:ℤ):ℂ)*(z.lead 1 1*1))
  rw [Int.cast_one,one_mul,mul_one,ha]
  convert embed z.env (prod [num 2,J,Lift.t,A]) using 1
  simp only [prod,Form.val,z.A_val ht]
  push_cast
  change _ = 2*(Complex.I*(z.t*z.u.first z.L))
  ring

include ht in
theorem rule_s (hb : 2*z.lead 2 2 = Complex.I*z.u.n*z.u.second) :
    rs.Holds z.env := by
  change Packed.Gives z.env (asPacked (times J (times n Lift.B))) (((2:ℤ):ℂ)*(z.lead 2 2*1))
  push_cast
  rw [mul_one,hb]
  convert embed z.env (times J (times n Lift.B)) using 1
  simp only [Form.val,z.B_val ht]
  change _ = Complex.I*(z.u.n*z.u.second)
  ring

end QS.ClockCurve.Curve.Slice.Lift.Coords

end

/-! Apply all four exact row identities to the two consecutive terms of the jet. -/

public section

namespace QS.ClockCurve.Curve.Slice.Lift.Coords

open ActiveClock Form

variable (z : Coords) {w : EndPlace z.u}
variable (hi : Input (standard w) z.env data (jetVars z.u.d z.u.s))
variable (ht : z.t^2 = z.u.g) (hp : 6*(z.u.C₀-Complex.I*z.u.C₂₁) = 58*z.u.g^2+8*z.u.g+1)

include hi ht hp in
theorem solve_a : z.lead 1 1 = 2*Complex.I*z.t*z.u.first z.L := by
  have he := z.checked hi Lift.first (z.fixed ht hp) z.u.four_rows.1.q
  simp only [qGoal,prod,val,z.A_val ht] at he
  push_cast at he
  change -2*(Complex.I*(z.u.n*(z.lead 1 1 + -2*(Complex.I*(z.t*z.u.first z.L))))) = 0 at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (by norm_num : (-2:ℂ) ≠ 0)
    Complex.I_ne_zero) z.u.nn)
  linear_combination he

include hi ht hp in
theorem solve_b : 2*z.lead 2 2 = Complex.I*z.u.n*z.u.second := by
  have ha := z.rule_a ht (z.solve_a hi ht hp)
  have he := z.checked hi Lift.second (by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact ha
    exact z.fixed ht hp j hj) z.u.four_rows.1.c
  simp only [cGoal,prod,neg,val,z.B_val ht] at he
  push_cast at he
  change 6*(Complex.I*(2*z.lead 2 2 + -1*(Complex.I*(z.u.n*z.u.second)))) = 0 at he
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (6:ℂ) ≠ 0) Complex.I_ne_zero)
  linear_combination he

include hi ht hp in
theorem solved : ∀ j ∈ rs :: ra :: profile, j.Holds z.env := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl | hj
  · exact z.rule_s ht (z.solve_b hi ht hp)
  rcases List.mem_cons.mp hj with rfl | hj
  · exact z.rule_a ht (z.solve_a hi ht hp)
  exact z.fixed ht hp j hj

include hi ht hp in
theorem solve_m (hn : z.t ≠ 0) : z.u.correction z.L = 0 := by
  have he := z.checked hi Lift.third (z.solved hi ht hp) z.u.four_rows.1.m
  simp only [mGoal,prod,val,z.M_val ht] at he
  push_cast at he
  change 6*(z.u.n*(z.t*z.u.correction z.L)) = 0 at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_left z.u.nn)).resolve_left hn

include hi ht hp in
theorem solve_n (hn : z.t ≠ 0) :
    3*z.lead 3 3 = 2*z.u.n*z.t*z.lead 2 2 := by
  have he := z.checked hi Lift.fourth (z.solved hi ht hp) z.u.four_rows.2
  simp only [nGoal,sum,prod,Form.sq,val,z.M_val ht,z.B_val ht,z.solve_m hi ht hp hn,mul_zero,add_zero] at he
  push_cast at he
  change 216*z.lead 3 3 + -72*(Complex.I*(z.u.n*z.u.n*(z.t*z.u.second))) = 0 at he
  linear_combination he/72 - z.u.n*z.t*z.solve_b hi ht hp

include hi ht hp in
theorem coeff (hr : z.r ≠ 0) (hg : z.u.g ≠ 0) : z.u.Coeff z.r z.L := by
  have hn := z.u.nn
  have ht' : z.t ≠ 0 := fun he => hg (by rw [← ht,he]; ring)
  refine ⟨hg,hr,hp,?_,?_,?_,z.solve_m hi ht hp ht'⟩
  · have he := z.solve_a hi ht hp
    rw [lead,pow_one] at he
    field_simp at he
    rw [← ht]
    linear_combination -he
  · have he := z.solve_b hi ht hp
    rw [lead] at he
    field_simp at he
    rw [← ht]
    linear_combination he
  · have he := z.solve_n hi ht hp ht'
    unfold lead at he
    field_simp at he
    rw [← ht]
    linear_combination -he

end QS.ClockCurve.Curve.Slice.Lift.Coords

end

/-! Full-speed lift after excluding the lower fractional powers. -/

public section

namespace QS.ClockCurve.Curve

open Slice.Lift

theorem Expansion.coeff {u : Curve} {w : EndPlace u} {r L t : ℂ}
    (h : Expansion w r L t) (hr : r ≠ 0) (hg : u.g ≠ 0)
    (hp : 6*(u.C₀-Complex.I*u.C₂₁) = 58*u.g^2+8*u.g+1) : u.Coeff r L := by
  have ht : t ≠ 0 := fun he => hg (by rw [← h.spin,he,zero_pow (by decide : 2 ≠ 0)])
  obtain ⟨a,ha,ha'⟩ := h.modes ht hr (by decide : 1 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 1 1)
  obtain ⟨b,hb,hb'⟩ := h.modes ht hr (by decide : 2 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 2 2)
  obtain ⟨e,he,_⟩ := h.modes ht hr (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 1)
  obtain ⟨f,hf,_⟩ := h.modes ht hr (by decide : 3 ≤ 4)
    (by unfold TransportPairs.slot; decide : TransportPairs.slot 3 3)
  let z : Coords := ⟨u,t,L,r,a,b,e,f⟩
  have hi := Coords.input (z := z) (w := w) h ha ha' hb hb' he hf
  exact z.coeff hi h.spin hp hr hg

end QS.ClockCurve.Curve
