module

public import QS.Lib.ClockZeroPlaceOppositeRows
public import QS.Lib.ClockDiskInputCurve
import QS.Lib.CertSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-!
# Unrestricted C₄₂ in the exceptional chart

Only at exponent one is this equation needed. The two scaled seventh
jets fit into the slots freed by shifting the oscillator indices up by
twenty. The new slots 22 to 24 receive the extra disk parameters.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.ZeroPlace

open LaurentSeries TaylorField ActiveClock UnitPlace Code PressurePlace PressurePlace.Face Cert RowLift

noncomputable section

namespace Code.Small.Disk

variable {u : Curve} {v : Place} {j : ℂ} {y : ℕ → ℂ}

def extra {F : Type*} (z : ℕ → F) (a b c d e : F) (i : ℕ) :=
  if i = 20 then a else if i = 21 then b else if i = 22 then c else if i = 23 then d
  else if i = 24 then e else z i

def p7 (u : Curve) := (derivative ℂ)^[7] u.p * u.k^15
def q7 (u : Curve) (j : ℂ) := (derivative ℂ)^[7] (PhaseTest.q u j) * u.k^10

def data (u : Curve) (j : ℂ) := extra (ZeroPlace.shifted u j (-1)) (p7 u) (q7 u j)
  (u.diskVars 39) (u.diskVars 40) (u.diskVars 41)

theorem frame (w : Local u v)
    (f : Frame u v (PhaseTest.data u j) y u.x u.p (PhaseTest.q u j))
    {a b : ℂ} (ha : At v (p7 u) a) (hb : At v (q7 u j) b) :
    ∃ c d e, Frame u v (data u j) (extra y a b c d e)
      (u.shift (-j)) u.p (PhaseTest.q u j) := by
  obtain ⟨d,hd⟩ := ((center w.toChart).mode (l := 3) (m := 1) (by decide)
    (by unfold TransportPairs.slot; decide)).2
  obtain ⟨e,he⟩ := ((center w.toChart).mode (l := 3) (m := 3) (by decide)
    (by unfold TransportPairs.slot; decide)).2
  have g := shift_frame (e := -1) f
  refine ⟨↑(u.d.profiles.b 4 0),d,e,g.k,g.ki,?_,?_,f.ep,f.eq,?_,?_⟩
  · intro i hi
    by_cases h : 20 ≤ i ∧ i ≤ 24
    · obtain ⟨hl,hu⟩ := h
      interval_cases i
      · exact ha
      · exact hb
      · exact At.fixed _ _
      · exact hd
      exact he
    simp only [data,extra,ite_eq_right (by omega : i ≠ 20),ite_eq_right (by omega : i ≠ 21),
      ite_eq_right (by omega : i ≠ 22),ite_eq_right (by omega : i ≠ 23),
      ite_eq_right (by omega : i ≠ 24)]
    exact g.fixed _ hi
  · change u.shift ((-1:ℤ)*j) = u.shift (-j)
    rw [Int.cast_neg,Int.cast_one,neg_one_mul]
  · intro i hi; have hp := f.pf i hi; interval_cases i <;> exact hp
  intro i hi; have hq := f.qf i hi; interval_cases i <;> exact hq

private theorem kept {i : ℕ} (hx : i ≠ 4) (hi : i < 20 ∨ 25 ≤ i) :
    data u j i = PhaseTest.data u j i := by
  rw [data,extra,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
    ite_eq_right (by omega),ite_eq_right (by omega),ZeroPlace.shifted,ite_eq_right hx]

/-- Every unshifted signed jet reads only unchanged slots, including
the modes that moved from 19–24 to 39–44. -/
private theorem signed_kept {F : Type*} [CommRing F] {z w : ℕ → F}
    (agree : ∀ i, i ≠ 4 → i < 20 ∨ 25 ≤ i → z i = w i) {i : ℕ} (hx : i ≠ 4) :
    (ClockPhase.signed i).val z = (ClockPhase.signed i).val w := by
  by_cases ho : 19 ≤ i ∧ i < 25
  · rw [ClockPhase.signed,ite_eq_left ho,Formula.val,Formula.val]
    exact agree _ (by omega) (by omega)
  rw [ClockPhase.signed,ite_eq_right ho]
  by_cases hl : i < 39
  · rw [ite_eq_left hl,signedVar]
    have h := agree i hx (by omega)
    by_cases h₁ : i < 12
    · rw [ite_eq_left h₁,Formula.val,Formula.val,h]
    rw [ite_eq_right h₁]
    by_cases h₂ : i < 19
    · simp only [ite_eq_left h₂,Formula.val,h,agree 19 (by decide) (by decide),
        agree (i-7) (by omega) (by omega)]
    rw [ite_eq_right h₂,ite_eq_right (by omega),Formula.val,Formula.val,h]
  rw [ite_eq_right hl,Formula.val,Formula.val]
  exact agree _ (by omega) (by omega)

private theorem common (u : Curve) (hj : j^2 = -1) {i : ℕ} (hx : i ≠ 4)
    (hi : i < 31 ∨ 35 ≤ i ∧ i < 39 ∨ 48 ≤ i) :
    (project i).val (data u j) = u.diskVars i := by
  have hp : project i = ClockPhase.signed i := by
    rw [project,ite_eq_right hx]
    rcases hi with h|⟨hl,hu⟩|h
    · rw [ite_eq_left h]
    · rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hu]
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ClockPhase.signed,ite_eq_right (by omega),ite_eq_right (by omega)]
  rw [hp]
  refine (signed_kept (w := PhaseTest.data u j) (fun _ => kept) hx).trans ?_
  rw [PhaseTest.signed_val u hj]
  unfold diskVars
  split <;> first | omega | rfl

private theorem undo_shift {F : Type*} [Field F] {z : ℕ → F} {k x n j : F}
    (hk : k ≠ 0) (h1 : z 1 = k⁻¹) (h2 : z 2 = n)
    (h4 : z 4 = x - (-1*j*n)/k^2) (h19 : z 19 = j) :
    (project 4).val z = x := by
  simp only [project,translate,ite_true,Formula.val,prod,List.foldr,num,power,Code.sq,
    Code.X,Code.J,Code.n,h19,h4,h2,h1,Int.cast_neg,Int.cast_one]
  field_simp
  ring

private theorem tilt (u : Curve) (j : ℂ) :
    (project 4).val (data u j) = u.diskVars 4 := by
  refine undo_shift (z := data u j) (x := u.x) (n := c u.n) (j := c j)
    u.nk (jet_k_inv u.hr u.hs) (jet_n _ _) ?_ rfl
  change u.shift ((-1:ℤ)*j) = _
  rw [shift,map_mul,map_mul,map_intCast,Int.cast_neg,Int.cast_one,K]

private theorem seventh_p (u : Curve) (j : ℂ) :
    (project 42).val (data u j) = u.diskVars 42 := by
  have h1 : data u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
  change (Formula.mul (power (Formula.x 1) 15) (Formula.x 20)).val (data u j) =
    (derivative ℂ)^[7] u.p
  rw [Formula.val,Formula.val,val_power,Formula.val,h1]
  change (u.k⁻¹)^15 * p7 u = _
  rw [p7,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ u.nk),mul_one]

/-- The two seventh jets use the same p term, with opposite signs. -/
private theorem seventh_diff {F : Type*} [CommRing F] (z : ℕ → F) :
    (project 43).val z = z 19 * (z 1 ^ 10 * z 21 - (project 42).val z) := by
  change (Formula.mul Code.J (Formula.add (Formula.mul (power (Formula.x 1) 10) (Formula.x 21))
    (Code.neg (project 42)))).val z = _
  simp only [Formula.val,Code.neg,num,Code.J,val_power,Int.cast_neg,Int.cast_one,
    neg_one_mul,sub_eq_add_neg]

private theorem seventh_Y (u : Curve) (hj : j^2 = -1) :
    (project 43).val (data u j) = u.diskVars 43 := by
  have hj' : c j^2 = -1 := by rw [← map_pow,hj,map_neg,map_one]
  have h1 : data u j 1 = u.k⁻¹ := jet_k_inv u.hr u.hs
  have h19 : data u j 19 = c j := rfl
  have h21 : data u j 1 ^ 10 * data u j 21 = (derivative ℂ)^[7] (PhaseTest.q u j) := by
    rw [h1]
    change (u.k⁻¹)^10 * q7 u j = _
    rw [q7,inv_pow,mul_left_comm,inv_mul_cancel₀ (pow_ne_zero _ u.nk),mul_one]
  rw [seventh_diff,h19,h21,PhaseTest.q_jet,seventh_p]
  have recover (p y : Ser) : c j * (p - c j*y - p) = y := by linear_combination -y*hj'
  exact recover ((derivative ℂ)^[7] u.p) ((derivative ℂ)^[7] u.Y)

-- The kernel must compare the exceptional slots of both environments,
-- including the four displaced coefficients.
set_option maxHeartbeats 1600000 in
theorem project_val (u : Curve) (hj : j^2 = -1) (i : ℕ) :
    (project i).val (data u j) = u.diskVars i := by
  by_cases hx : i = 4
  · subst i; exact tilt u j
  by_cases hi : i < 31 ∨ 35 ≤ i ∧ i < 39 ∨ 48 ≤ i
  · exact common u hj hx hi
  by_cases hz : i < 35
  · have hl : 31 ≤ i := by omega
    have he : u.diskVars i = 0 := by interval_cases i <;> rfl
    rw [he,project,ite_eq_right hx,ite_eq_right (by omega),ite_eq_left hz]
    simp [zeroF,Formula.val]
  have hl : 39 ≤ i := by omega
  have hu : i < 48 := by omega
  interval_cases i
  · rfl
  · rfl
  · rfl
  · exact seventh_p u j
  · exact seventh_Y u hj
  all_goals rfl

theorem equation (hh : valid = true) (hj : j^2 = -1)
    (hB : u.B = 0) (hI : u.d.profiles.I₂ = 0) (hz : eval u.diskVars Quartic.row42 = 0) :
    eval (data u j) shifted = 0 := by
  obtain ⟨hp,hs⟩ := Bool.and_eq_true_iff.mp hh
  have hk : data u j 0 * data u j 1 = 1 := by
    change u.k * jetVars u.d u.s 1 = _
    rw [jet_k_inv u.hr u.hs]
    exact mul_inv_cancel₀ u.nk
  have hn : data u j 2 * data u j 3 = 1 := by
    change jetVars u.d u.s 2 * jetVars u.d u.s 3 = _
    rw [jet_n,jet_n_inv]
    exact mul_inv_cancel₀ u.cn
  have hj' : data u j 19 ^ 2 = -1 := by
    change c j ^ 2 = _
    rw [← map_pow,hj,map_neg,map_one]
  have h26 : u.diskVars 26 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.b 1 1) u.s = _
    rw [ActiveClock.taylor_const,show (u.d.profiles.b 1 1:ℂ) = 0 from hB,map_zero]
  have h35 : u.diskVars 35 = 0 := by
    change Pressure.taylorAt (fun _ => u.d.profiles.I₂) u.s = _
    rw [ActiveClock.taylor_const,hI,Complex.ofReal_zero,map_zero]
  rw [shifted,reduce_ser _ hk hn hj',Formula.eval_poly _ hs,val_substitute _ _ hp,
    funext (project_val u hj),row,eval_cut h26 h35,hz]

end Code.Small.Disk

end

end QS.ClockCurve.Curve.ZeroPlace
