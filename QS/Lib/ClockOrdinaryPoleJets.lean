module

public import QS.Lib.ClockOrdinaryPoleProbe
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Evaluate an order of a packed equation in the common jet
calculus. The three scales in Frame now all equal k. -/

@[expose] public section

namespace QS.ClockCurve.Curve.OrdinaryPole

open TaylorField LaurentSeries ActiveClock IntermediateField Ramification Cert RowLift

noncomputable section

namespace Series

open Slice.Lift (asPacked embed)

def frame (u : Curve) : Frame := ⟨u.k,u.k,u.k,u.nk,u.nk,u.nk⟩

def height (e : Degree) : ℤ := e.1 + e.2.1 + e.2.2

theorem unit (u : Curve) (e : Degree) : (frame u).unit e = u.k ^ height e := by
  simp only [frame,Frame.unit,height,zpow_add₀ u.nk]

def guard (d : ℕ) (z : ℤ × ℕ) :=
  Nat.blt z.2 (256^39) && decide (height (weight z.2 39) ≤ d)

def mon (p : ℕ → Seq) (m : ℕ) : ℕ → Seq
  | 0 => Seq.cn (.num 1)
  | j+1 => if Nat.beq (digit m j) 0 then mon p m j
    else Seq.mul (mon p m j) (Seq.pow (p j) (digit m j))

def row (keep : Bool) (d : ℕ) (p : ℕ → Seq) : CPoly → Seq
  | [] => Seq.cn (.num 0)
  | z :: l =>
    let n := ((d:ℤ) - height (weight z.2 39)).toNat
    Seq.add (Seq.shift keep n (Seq.mul (Seq.cn (.num z.1)) (mon p z.2 39))) (row keep d p l)

variable {u : Curve} {v : Place} {t : Probe u v} {z : ℕ → ℂ} {p : ℕ → Seq}
  {l : CPoly} {d : ℕ}

def Input (t : Probe u v) (z : ℕ → ℂ) (p : ℕ → Seq) :=
  ∀ i < 39, t.Has z ((frame u).scaled (jetVars u.d u.s) i) (p i)

theorem Input.mono (h : Input t z p) {m : ℕ} (hm : m < 256^39) :
    t.Has z (Cert.mono ((frame u).scaled (jetVars u.d u.s)) m) (mon p m 39) := by
  rw [Slice.mono_short _ hm]
  suffices hh : ∀ j ≤ 39, t.Has z
      (∏ i ∈ Finset.range j, (frame u).scaled (jetVars u.d u.s) i ^ digit m i)
      (mon p m j) from hh _ le_rfl
  intro j
  induction j with
  | zero =>
    intro _
    rw [Finset.range_zero,Finset.prod_empty,mon]
    exact t.one z
  | succ j ih =>
    intro hj
    rw [Finset.prod_range_succ,mon]
    split
    · rename_i hq
      rw [Nat.eq_of_beq_eq_true hq,pow_zero,mul_one]
      exact ih (Nat.le_of_succ_le hj)
    exact (ih (Nat.le_of_succ_le hj)).mul ((h j hj).pow _)

theorem scale_eq (u : Curve) {m : ℕ} (hd : height (weight m 39) ≤ d) :
    (frame u).unit (weight m 39) / u.k^d = q u^((d:ℤ) - height (weight m 39)).toNat := by
  rw [unit,q,inv_pow,← zpow_natCast,← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hd),
    zpow_sub₀ u.nk,inv_div]

theorem Input.eval (h : Input t z p) (hg : l.all (guard d) = true) :
    t.Has z (Cert.eval (jetVars u.d u.s) l / u.k^d) (row t.keep d p l) := by
  induction l with
  | nil =>
    rw [eval_nil,zero_div,row]
    simpa using t.num z 0
  | cons a l ih =>
    obtain ⟨ha,hg⟩ := Bool.and_eq_true_iff.mp hg
    obtain ⟨hm,he⟩ := Bool.and_eq_true_iff.mp ha
    have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
    rw [eval_cons,add_div,row]
    apply Probe.Has.add _ (ih hg)
    convert ((t.num z a.1).mul (h.mono hm')).shift ((d:ℤ)-height (weight a.2 39)).toNat using 1
    rw [(frame u).mono _ hm',← scale_eq u (of_decide_eq_true he)]
    ring

def check (keep : Bool) (d : ℕ) (p : ℕ → Seq) (l : CPoly) (i : ℕ)
    (rules : List Packed.Rule) (goal : Form) :=
  let a := (asPacked (row keep d p l i)).rewriteAll rules
  let b := asPacked goal
  l.all (guard d) && Packed.check (a.plus a) (b.plus b)

theorem Input.checked (h : Input t z p) {i : ℕ} {rules : List Packed.Rule} {goal : Form}
    (hi : i ≤ t.depth) (hr : ∀ r ∈ rules, Packed.Rule.Holds r z)
    (hc : check t.keep d p l i rules goal = true) (he : Cert.eval (jetVars u.d u.s) l = 0) :
    goal.val z = 0 := by
  obtain ⟨hg,hc⟩ := Bool.and_eq_true_iff.mp hc
  have hh := h.eval hg
  rw [he,zero_div] at hh
  have ha := (embed z (row t.keep d p l i)).rewriteAll hr
  have hb := embed z goal
  have hq := (ha.add ha).checked (hb.add hb) hc
  rw [← two_mul,← two_mul] at hq
  rw [← mul_left_cancel₀ two_ne_zero hq]
  exact hh.zero i hi

end Series

end

end QS.ClockCurve.Curve.OrdinaryPole
