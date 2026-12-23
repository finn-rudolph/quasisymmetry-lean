module

public import QS.Lib.IndependentClockExclusionCapJets
public import QS.Lib.IndependentClockExclusionFastForms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.CharP.IntermediateField

/-! Normalize the two strict polynomial remainders and feed them
back into the triangular differential comparison. -/

@[expose] public section

namespace QS.ClockExclusion

open TaylorField ActiveClock MomentField LaurentSeries Weight Cert

noncomputable section

namespace Site

variable (u : Site)

theorem jet13 : u.jets 13 = derivative ℂ u.Y := taylor_deriv _ _
theorem jet14 : u.jets 14 = derivative ℂ (derivative ℂ u.Y) := taylor_second _
theorem jet6 : u.jets 6 = derivative ℂ u.p := taylor_deriv _ _
theorem jet1 : u.jets 1 = u.k⁻¹ := jet_k_inv u.data.regular u.data.center
theorem jet2 : u.jets 2 = u.n := jet_n _ _

theorem dh : derivative ℂ u.h = u.j-u.h^2 := by
  unfold h j
  by_cases hy : u.Y = 0
  · simp [hy]
  rw [div_eq_mul_inv,derivative_mul,derivative_inv hy]
  ring

theorem eq_val (hy : u.Y ≠ 0) : u.eQ = highQ.val u.jets * (u.Y⁻¹)^2 := by
  rw [highQ_val,u.jet1,u.jet2,u.jet13,u.jet14,eQ,u.dh]
  change _ = q _ _ u.x u.p u.Y _ _ * _
  unfold q qMain j h W
  field_simp [u.kn]
  ring

theorem em_val (hy : u.Y ≠ 0) :
    u.eM = (12:Ser)⁻¹ * (highM.val u.jets * u.k^2 * (u.Y⁻¹)^4) := by
  let := charZero_of_injective_algebraMap (algebraMap ℂ Ser).injective
  rw [highM_val,u.jet1,u.jet2,u.jet6,u.jet13,u.jet14,eM,u.dh]
  change _ = _ * (mPoly _ _ u.x u.p _ u.Y _ _ * _ * _)
  unfold mPoly mMain j h W
  field_simp [u.kn]
  ring

end Site

namespace Window

variable {w : Window} {n : ℕ} {L : ℚ}

def level (w : Window) (k d y : ℤ) (s : ℚ) := k + d*s + y*(2+w.m) - w.saving

theorem All.face (h : w.All L) (hl : 0 ≤ L) {k d y : ℤ} (hd : 0 ≤ d) {p : CPoly} {f : Form}
    (hc : fastCheck k d y p f = true) (hr : eval w.u.jets p = 0) :
    w.Cap L n (f.val w.u.jets) (w.level k d y w.s) (w.level k d y w.m) := by
  rw [fastCheck,Bool.and_eq_true,List.all_eq_true] at hc
  have he : w.level k d y w.s ≤ w.level k d y w.m := by
    unfold level
    have : (0:ℚ) ≤ d := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_left w.le this]
  have hi := h.poly (n := n) hl he (addP p (negP f.code)) (fun i hi =>
    ⟨fast_le w.pos w.le w.twice (hc.2 i hi),fast_le (w.pos.trans_le w.le)
      le_rfl (by linarith [w.pos,w.le]) (hc.2 i hi)⟩)
  have hh := hi.neg
  rw [eval_addP,eval_negP,hr,zero_add,neg_neg,Form.eval_code _ _ hc.1] at hh
  exact hh

theorem Good.improve (hg : w.Good) : w.Improvement := by
  intro L hl h n
  have hr := w.u.data.four_rows
  have he := add_le_add w.le w.le
  constructor
  · rw [Quad,w.u.eq_val hg.fast.ne]
    have hf := h.face (n := n) hl (by decide) fastQ hr.1.q
    exact (Cap.mul hl hf (Cap.pow hl (h n).yi 2)).improve
      (by unfold level; push_cast; linarith [w.saving_pos])
      (by unfold level; push_cast; linarith) he
  rw [Quad,w.u.em_val hg.fast.ne]
  have hf := h.face (n := n) hl (by decide) fastM hr.1.m
  have hc : (12:Ser)⁻¹ ∈ w.u.d.pairClockField w.u.s := inv_mem (ofNat_mem _ _)
  have hm := Cap.mul hl (Cap.mul hl hf (Cap.pow hl (h n).k 2)) (Cap.pow hl (h n).yi 4)
  exact (Cap.scalar hl hc hm).improve
    (by unfold level; push_cast; linarith [w.saving_pos])
    (by unfold level; push_cast; linarith) he

/-- For every fixed derivative eventually the sharper rate wins. -/
def Grows (w : Window) (y : Ser) (A : ℚ) :=
  ∀ i : ℕ, OrdGe w.u.o ((derivative ℂ)^[i] y) (-A-i*w.s)

theorem squeeze {y : Ser} {A B : ℚ}
    (h : ∀ j n : ℕ, w.Cap (j*w.saving) n y A B) : w.Grows y A := by
  intro i
  obtain ⟨j,hj⟩ := exists_nat_gt ((-A-i*w.s+B+i*w.m)/w.saving)
  have hh := (div_lt_iff₀ w.saving_pos).mp hj
  exact ((h j i).atJet i le_rfl).mono (le_min le_rfl (by linarith))

theorem Good.derivatives (hg : w.Good) : w.Grows w.u.p w.s ∧ w.Grows w.u.h w.s :=
  ⟨squeeze (fun j n => (hg.gain hg.improve j n).p),squeeze (fun j n => (hg.gain hg.improve j n).h)⟩

end Window
end
end QS.ClockExclusion
