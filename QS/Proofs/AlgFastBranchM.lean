module

public import QS.Proofs.AlgFastBranchRestrict
public import QS.Lib.ParticularAlgM
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The reduced third pressure row on the regular horizon chart.
The scaled third derivatives are obtained by differentiating
the scaled second derivatives using the regular derivation. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open Pressure LaurentSeries RowLift Cert Symbols Rows

noncomputable section

theorem m_row {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s) :
    Cert.eval ((polar h).input (constants d s)) Mrow = 0 :=
  taylor_of_input_zero (Rows.auxRegular h.regular) h.center M_slots
    (lift_spec h.regular h.center h.particular) (fun _ h₀ => reduced_M h.regular h.rows h₀)

namespace Polar

variable (w : Polar)

def L₃ := w.D w.P+3*w.L*w.P
def M₃ := w.D w.U+3*w.L*w.U

theorem third_scale (hp : w.p ≠ 0) (z : Germ) :
    w.c^4*derivative ℂ z = w.D (w.c^3*z) + 3*w.L*(w.c^3*z) := by
  have h : w.D (w.c^3) = -3*w.L*w.c^3 := by
    rw [pow_succ,pow_two,w.D.leibniz,w.D.leibniz,w.dc hp]
    simp only [smul_eq_mul,L]
    ring
  rw [w.D.leibniz,h,smul_eq_mul,smul_eq_mul,w.apply z]
  ring

theorem p3 (hp : w.p ≠ 0) :
    w.c^4*derivative ℂ (derivative ℂ (derivative ℂ w.p)) = w.L₃ := by
  rw [w.third_scale hp,w.p2 hp]; rfl

theorem t3 (hp : w.p ≠ 0) :
    w.c^4*derivative ℂ (derivative ℂ (derivative ℂ w.T)) = w.M₃ := by
  rw [w.third_scale hp,w.t2 hp]; rfl

end Polar

namespace Signed

variable {w : Polar} {u : Signed w} (f : u.Regular)

include f in
theorem m_low (d : ℕ → ℂ) (i : ℕ) (hi : i ∈ Symbols.slots) :
    LowRow.slots u.horizon w.c (w.input d) i := by
  have he : w.e ∈ u.horizon := u.e_regular (a' := f.δ u.a₀) rfl
  have h : i = 8 ∨ i = 15 ∨ i ∈ Tests.cSlots := by
    have h : Symbols.slots.all (fun j => decide (j = 8 ∨ j = 15 ∨ j ∈ Tests.cSlots)) = true :=
      by decide
    exact of_decide_eq_true (List.all_eq_true.mp h i hi)
  have hc := u.c_low f.n d he
  have h₃ (z : Germ) (hz : w.c^3*z ∈ u.horizon) :
      w.c^4*derivative ℂ z ∈ u.horizon := by
    rw [w.third_scale u.hp]
    exact add_mem (f.closed _ hz)
      (mul_mem (mul_mem (ofNat_mem _ 3) (sub_mem u.a₀.property (mul_mem u.hB u.hv))) hz)
  rcases h with rfl|rfl|h
  · change (w.c^4*derivative ℂ (derivative ℂ (derivative ℂ w.p)))^1 ∈ u.horizon
    rw [pow_one]
    apply h₃
    simpa only [pow_one] using
      (show (w.c^3*derivative ℂ (derivative ℂ w.p))^1 ∈ u.horizon from hc 7 (by decide))
  · change (w.c^4*derivative ℂ (derivative ℂ (derivative ℂ w.T)))^1 ∈ u.horizon
    rw [pow_one]
    apply h₃
    simpa only [pow_one] using
      (show (w.c^3*derivative ℂ (derivative ℂ w.T))^1 ∈ u.horizon from hc 14 (by decide))
  exact hc i h

end Signed

end

end QS.ParticularAlg.Fast.Branch
