module

public import QS.Lib.ClockLeadingMatchComparison
public import QS.Lib.ClockEndBalanceValues

/-! Read a single weight of a row in 48 slots. The higher-weight
exclusion is part of the test. Each term of lower weight contains
a positive power of 1/k multiplying regular inputs. -/

@[expose] public section

namespace QS.ClockCurve.Curve.LeadingMatch

open ActiveClock Cert RowLift Slice.Lift PressurePlace.DiskWeight

noncomputable section

def Slots {u : Curve} (w : EndPlace u) (fast : Bool) (X : ℕ → ℂ) (y : ℕ → Ser) :=
  ∀ i < 48, AtValue w (scaled (weights fast) u.k⁻¹ y i) ((src fast i).val X)

namespace Slots

variable {u : Curve} {w : EndPlace u} {fast : Bool} {X : ℕ → ℂ} {y : ℕ → Ser}
  {m d : ℕ} (h : Slots w fast X y)
include h

theorem monomial (hm : m < 256^48) :
    AtValue w (mono (scaled (weights fast) u.k⁻¹ y) m) ((Cap.mon (src fast) m 48).val X) := by
  rw [mono_eq_prod_lt _ hm]
  suffices hh : ∀ j ≤ 48, AtValue w
      (∏ i ∈ Finset.range j, scaled (weights fast) u.k⁻¹ y i ^ digit m i)
      ((Cap.mon (src fast) m j).val X) from hh _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Finset.range_zero,Finset.prod_empty,Cap.mon,Form.val,Int.cast_one,map_one]
      using AtValue.fixed w 1
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ,Cap.mon]
    split
    · next hz =>
      rw [Nat.eq_of_beq_eq_true hz,pow_zero,mul_one]
      exact ih (Nat.le_of_succ_le hj)
    · rw [Form.val,Cap.raised_val]
      exact (ih (Nat.le_of_succ_le hj)).mul ((h j hj).pow _)

theorem term (hk : w.o u.k < 0) (hm : m < 256^48)
    (hd : mass (weights fast) m ≤ d + digit m 1) :
    AtValue w (u.k⁻¹^d * mono y m)
      (if mass (weights fast) m = d + digit m 1 then (Cap.mon (src fast) m 48).val X else 0) := by
  let r := d + digit m 1 - mass (weights fast) m
  rw [term_eq (weights fast) (inv_ne_zero u.nk) y m d r (Nat.sub_add_cancel hd)]
  split
  · next he =>
    rw [show r = 0 by unfold r; omega,pow_zero,one_mul]
    exact h.monomial hm
  · next he =>
    have hv : AtValue w u.k⁻¹ 0 := by rw [AtValue,map_zero,sub_zero]; exact w.small_inv hk
    simpa only [zero_pow (show r ≠ 0 by unfold r; omega),zero_mul]
      using (hv.pow r).mul (h.monomial hm)

theorem layer (hk : w.o u.k < 0) {l : CPoly}
    (hs : l.all (fun a => Nat.blt a.2 (256^48) && Nat.ble (mass (weights fast) a.2)
       (d + digit a.2 1)) = true) :
    AtValue w (u.k⁻¹^d * eval y l) ((plug fast d l).val X) := by
  induction l with
  | nil =>
    rw [eval_nil,mul_zero,plug,Cap.Boundary.nilSlot,Form.val,Form.val,Form.val,
      Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
    simpa only [map_zero] using AtValue.fixed w 0
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp hs
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hh := ((AtValue.fixed w (a.1:ℂ)).mul (h.term hk (Nat.blt_eq.mp hm)
      (Nat.le_of_ble_eq_true hd))).add (ih hl)
    rw [map_intCast,mul_left_comm,← mul_add,← eval_cons] at hh
    rw [plug]
    split
    · next he =>
      rw [ite_eq_left he] at hh
      exact hh
    · next he =>
      rw [ite_eq_right he,mul_zero,zero_add] at hh
      exact hh

theorem equation (hk : w.o u.k < 0) {p : Packed} (hs : safe fast d p = true)
    (he : Packed.Gives y p 0) : (plug fast d p.terms).val X = 0 := by
  obtain ⟨ho,hs⟩ := Bool.and_eq_true_iff.mp hs
  have hh := h.layer hk hs
  rw [show eval y p.terms = 0 from he ho,mul_zero] at hh
  exact hh.unique (by simpa only [map_zero] using AtValue.fixed w 0)

end Slots

end

end QS.ClockCurve.Curve.LeadingMatch
