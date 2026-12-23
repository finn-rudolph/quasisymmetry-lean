module

public import QS.Lib.ClockUnitPlaceLiftInput
import QS.Lib.ClockCurveExclusionLift
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Soundness of the lower coefficient and of the two integer projections. -/

@[expose] public section

namespace QS.ClockCurve.Curve.UnitPlace

open LaurentSeries TaylorField MomentField ActiveClock IntermediateField

noncomputable section

variable {u : Curve} {v : Place} {x y s r : Ser} {a b μ : ℂ}

namespace Lift

open RowLift Form
open Packed (Rule Gives const)

variable {w : Sample u v} {j A D : ℂ} {d : ℚ} {keep : Bool} {z : ℕ → ℂ}
  {X : ℕ → ℂ} {p : Packed}

theorem rules_hold (e : Tuned w j) (A D : ℂ) (d : ℚ) (z : ℕ → ℂ) :
    ∀ r ∈ rules, Rule.Holds r (point w j A D d z) := by
  let X := point w j A D d z
  have hp : pp.Holds X := by
    unfold pp
    apply Tilt.unary
    apply Eq.mp (congrArg (Gives X _) ?_) (Slice.Lift.embed X _)
    simp only [sum,Form.val]
    push_cast
    change -1+(2*(u.d.profiles.b 0 2:ℂ)+ -4*u.d.profiles.b 2 0) = 1*u.d.profiles.pp
    have hh := e.d
    rw [d₀] at hh
    linear_combination hh
  have hc : cos.Holds X := by
    unfold cos
    apply Tilt.unary
    apply Eq.mp (congrArg (Gives X _) ?_) (Slice.Lift.embed X _)
    simp only [prod,Form.val]
    push_cast
    change -4*(j*u.n) = 1*w.wave 19
    rw [e.cos]
    ring
  have hk : kk.Holds X := by
    unfold kk
    apply Tilt.binary
    apply Eq.mp (congrArg (Gives X _) ?_) (Slice.Lift.embed X _)
    simp only [Face.profile,prod,Form.val,Form.sq]
    push_cast
    change 4*((u.d.profiles.I₂:ℂ)*u.d.profiles.I₂ + -3*(j*u.B)) = w.k*w.k
    linear_combination -e.k
  have hj : Tilt.rj.Holds X := by
    apply Tilt.binary _ (const (-1)) 39 39
    change Gives _ _ (j*j)
    rw [← pow_two,e.js]
    simpa using Packed.num X (-1)
  have hk' : Tilt.rk.Holds X := by
    apply Tilt.binary _ (const 1) 0 1
    change Gives _ _ (w.k*w.k⁻¹)
    rw [mul_inv_cancel₀ w.nk]
    simpa using Packed.num X 1
  have hn : Tilt.rn.Holds X := by
    apply Tilt.binary _ (const 1) 2 3
    change Gives _ _ (u.n*u.n⁻¹)
    rw [mul_inv_cancel₀ u.nn]
    simpa using Packed.num X 1
  change ∀ r ∈ rules, Rule.Holds r X
  simp only [rules,List.forall_mem_cons,hp,hc,hk,hj,hk',hn]
  simp

theorem read (e : Tuned w j) {f : Form} (hp : Gives (point w j A D d z) p 0)
    (hc : eqn p f = true) : f.val (point w j A D d z) = 0 := by
  have hr := rules_hold e A D d z
  exact ((hp.rewriteAll hr).checked ((Slice.Lift.embed _ f).rewriteAll hr) hc).symm

/-- Keep the signed substitution symbolic while reasoning about the check. -/
def lower (k : Bool) (a : Grade → Bool) (P : ℕ → Slice.Pair) (R : Weights)
    (b : Grade) (ok : Bool) (L : Cert.CPoly) : Packed :=
  let row := readRow k P R b L
  ⟨row.lo.terms,ok && L.all (test a R b) && row.ok⟩

theorem lower_ok {s : Window} {P : ℕ → Slice.Pair} {R : Weights} (b : Grade)
    {Y : ℕ → Ser} (hi : Input s X P R Y) (ok : Bool) (L : Cert.CPoly)
    (he : ok = true → Cert.eval Y L = 0) : Gives X (lower s.keep s.allow P R b ok L) 0 := by
  intro ho
  obtain ⟨hg,hr⟩ := Bool.and_eq_true_iff.mp ho
  obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp hg
  have hv := hi.row (d := b) (l := L) ht hr
  rw [he hs,zero_mul] at hv
  exact (s.unique hv).2

theorem layer_def (keep : Bool) (n : ℤ) (l : Cert.CPoly) :
    layer keep n l = lower keep pureG (data keep) Face.edge.R (.plain n)
      (goodRow true l) (useRow true l).terms := rfl

variable (h : Variation w j r d keep)
  (hi : Input h.step.window X (data keep) Face.edge.R (values u j (component u j)))

include hi

theorem layer_ok (n : ℤ) {l : Cert.CPoly} (he : Cert.eval (jetVars u.d u.s) l = 0) :
    Gives X (layer keep n l) 0 := by
  rw [layer_def]
  exact lower_ok (.plain n) hi (goodRow true l) (useRow true l).terms
    (fun hs => valid (u := u) (j := j) (sign := true) (fun _ => h.js) hs he)

theorem Q : Gives X (q keep) 0 := layer_ok h hi 2 u.four_rows.1.q

theorem C : Gives X (cRow keep) 0 := by
  unfold cRow
  simpa only [mul_zero] using (Slice.Lift.embed X (Form.times (Form.num (-1)) J)).mul
    (layer_ok h hi 3 u.four_rows.1.c)

theorem M : Gives X (mRow keep) 0 := by
  simpa only [mRow,mul_zero] using (Slice.Lift.embed X K).mul (layer_ok h hi 4 u.four_rows.1.m)

omit hi in
theorem projections (h : Variation w j r d true)
    (hi : Input h.step.window X (data true) Face.edge.R (values u j (component u j))) :
    Gives X combM 0 ∧ Gives X combN 0 := by
  have hN := layer_ok h hi 5 u.four_rows.2
  constructor
  · simpa only [combM,combN,nRow,mul_zero,add_zero] using
      (Slice.Lift.embed X (Form.prod [K,Form.num 12,N])).mul
        (((Packed.num X 5).mul (M h hi)).add
        (((Packed.num X 197).mul (Q h hi)).add ((Packed.num X (-44)).mul (C h hi))))
  · simpa only [combM,combN,nRow,mul_zero,add_zero] using
      (Slice.Lift.embed X (Form.prod [K,Form.num 3,N])).mul
        (hN.add (((Packed.num X 5023).mul (Q h hi)).add ((Packed.num X 360).mul (C h hi))))

end Lift

end

end QS.ClockCurve.Curve.UnitPlace
