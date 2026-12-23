module

public import QS.Lib.ClockEndBalanceWeight
public import QS.Lib.ClockCurveExclusionLeadingEnd

/-! Evaluate the highest k-degree layer of a packed row at prescribed
residues of all normalized inputs. Missing terms of lower degree are
discarded only after checking the bound for every monomial. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Cap

open ActiveClock Cert Slice Slice.Lift

noncomputable section

def mon (p : ℕ → Form) (m : ℕ) : ℕ → Form
  | 0 => .num 1
  | n+1 => if Nat.beq (digit m n) 0 then mon p m n
    else .times (mon p m n) (raised (p n) (digit m n))

def plug (p : ℕ → Form) (g : ℕ → ℤ) (d : ℤ) : CPoly → Form
  | [] => .plus (.num 1) (.num (-1))
  | a :: l =>
    if total g a.2 39 = d then
      .plus (.times (.num a.1) (mon p a.2 39)) (plug p g d l)
    else plug p g d l

theorem raised_val (X : ℕ → ℂ) (f : Form) (i : ℕ) : (raised f i).val X = (f.val X)^i := by
  induction i with
  | zero => simp [raised,Form.val]
  | succ i ih => rw [raised,Form.val,ih,pow_succ']

variable {u : Curve} {w : EndPlace u} {g : ℕ → ℤ} {p : ℕ → Form} {X : ℕ → ℂ}
  {y : ℕ → Ser} {d : ℤ} {l : CPoly}

def Slots (w : EndPlace u) (g : ℕ → ℤ) (X : ℕ → ℂ) (p : ℕ → Form) (y : ℕ → Ser) :=
  ∀ i < 39, AtValue w (scaled u g y i) ((p i).val X)

namespace Slots

variable (h : Slots w g X p y)
include h

theorem mono_at {m : ℕ} (hm : m < 256^39) :
    AtValue w (mono (scaled u g y) m) ((mon p m 39).val X) := by
  rw [mono_short _ hm]
  suffices hh : ∀ j ≤ 39, AtValue w (∏ i ∈ Finset.range j, scaled u g y i ^ digit m i)
      ((mon p m j).val X) from hh _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    simpa only [Finset.range_zero,Finset.prod_empty,mon,Form.val,Int.cast_one,map_one]
      using AtValue.fixed w 1
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ,mon]
    split
    · rename_i hq
      rw [Nat.eq_of_beq_eq_true hq,pow_zero,mul_one]
      exact ih (Nat.le_of_succ_le hj)
    · rw [Form.val,raised_val]
      exact (ih (Nat.le_of_succ_le hj)).mul ((h j hj).pow _)

theorem row (hk : w.o u.k < 0) (hl : l.all (bound g d) = true) :
    AtValue w (scale u d (eval y l)) ((plug p g d l).val X) := by
  induction l with
  | nil =>
    rw [eval_nil,scale,zero_mul,plug,Form.val,Form.val,Form.val,Int.cast_one,Int.cast_neg,Int.cast_one,add_neg_cancel]
    simpa only [map_zero] using AtValue.fixed w 0
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := Bool.and_eq_true_iff.mp hl
    obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    have hd' := of_decide_eq_true hd
    have hh := (AtValue.fixed w (a.1:ℂ)).mul (h.mono_at hm')
    rw [map_intCast,← scale_mono u g y hm',scale,← mul_assoc,← scale] at hh
    rw [eval_cons,scale,add_mul,← scale,← scale,plug]
    split
    · rename_i he
      rw [he] at hh
      exact hh.add (ih hl)
    · rename_i he
      have ht := lower hk (hd'.lt_of_ne he) (w.mem.mp hh.regular)
      have hh' : AtValue w (scale u d ((a.1:Ser)*mono y a.2)) 0 := by
        rw [AtValue,map_zero,sub_zero]
        exact ht
      simpa only [zero_add] using hh'.add (ih hl)

theorem equation (hk : w.o u.k < 0) (hl : l.all (bound g d) = true) (he : eval y l = 0) :
    (plug p g d l).val X = 0 := by
  have hh := h.row hk hl
  rw [he,scale,zero_mul,AtValue,zero_sub,← map_neg] at hh
  exact neg_eq_zero.mp (Place.small.const_zero hh)

end Slots

def check (p : ℕ → Form) (g : ℕ → ℤ) (d : ℤ) (l : CPoly) (factor : ℤ)
    (rules : List Packed.Rule) (goal : Form) :=
  l.all (bound g d) &&
    Packed.check ((Packed.times (Packed.const factor) (asPacked (plug p g d l))).rewriteAll rules)
      (asPacked goal)

theorem Slots.checked (h : Slots w g X p y) (hk : w.o u.k < 0)
    {factor : ℤ} {rules : List Packed.Rule} {goal : Form}
    (hc : check p g d l factor rules goal = true) (hr : ∀ r ∈ rules, r.Holds X)
    (he : eval y l = 0) : goal.val X = 0 := by
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hh := ((Packed.num X factor).mul (embed X (plug p g d l))).rewriteAll hr
  have heq := hh.checked (embed X goal) hc
  rw [h.equation hk hb he,mul_zero] at heq
  exact heq.symm

end

end QS.ClockCurve.Curve.Cap
