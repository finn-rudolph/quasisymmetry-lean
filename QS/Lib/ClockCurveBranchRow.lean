module

public import QS.Lib.ClockCurveBranchCode
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Scale by the signed clock h, including both phases at order two. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open ActiveClock MomentField Packed Cert Slice

noncomputable section

variable {u : Curve} {w : EndPlace u} {B : Base w}
  {l : Layer B} {X : ℕ → ℂ} {p : ℕ → Block} {y : ℕ → Ser}

structure Input {u : Curve} {w : EndPlace u} {B : Base w} (l : Layer B) (X : ℕ → ℂ)
    (p : ℕ → Block) (y : ℕ → Ser) : Prop where
  delta : X 46 = l.δ
  chi : X 47 = l.χ
  coeff : ∀ i < 39, l.J (y i * B.h ^ weight i) (val X (p i).a) (val X (p i).b)
    (val X (p i).d) (val X (p i).f)

namespace Input

variable (h : Input l X p y)
include h

theorem mono (m : ℕ) (n : ℕ) (hn : n ≤ 39) :
    let x := (∏ i ∈ Finset.range n, y i ^ digit m i) * B.h ^ degree m n
    x ∈ w.reg ∧ Block.Fits l X (monomial p m n) x := by
  induction n with
  | zero =>
    simp only [monomial,degree,zpow_zero,mul_one,Finset.range_zero,Finset.prod_empty]
    exact ⟨w.reg.one_mem,by simpa only [Int.cast_one] using Block.fits_num l X 1⟩
  | succ n ih =>
    specialize ih (Nat.le_of_succ_le hn)
    dsimp only at ih ⊢
    rw [monomial,degree,Finset.prod_range_succ]
    split
    · rename_i he
      have hh : digit m n = 0 := by simpa only [Nat.beq_eq] using he
      simpa only [hh,pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero] using ih
    rw [zpow_add₀ B.hn, mul_comm (↑(digit m n) : ℤ),zpow_mul, zpow_natCast,
      mul_mul_mul_comm _ (y n ^ _),← mul_pow]
    have hr := h.coeff n hn
    have hm : y n*B.h^weight n ∈ w.reg := by
      have ht : w.small (y n*B.h^weight n - c (val X (p n).a)) := Higher.of_ge hr.ord B.pos
      simpa only [sub_add_cancel] using w.reg.add_mem ht.regular (w.const (val X (p n).a))
    have hc : Block.Fits l X (p n) (y n * B.h^weight n) := fun _ => hr
    exact ⟨w.reg.mul_mem ih.1 (w.reg.pow_mem hm _),
      ih.2.mul h.delta h.chi (hc.pow h.delta h.chi _)⟩

theorem term_eval {d : ℤ} {a : ℤ × ℕ} (ha : guard d a = true) :
    Block.Fits l X (single p d a) ((a.1*Cert.mono y a.2)*B.h^d) := by
  obtain ⟨hm,hd⟩ := Bool.and_eq_true_iff.mp ha
  have hm' : a.2 < 256^39 := by simpa only [Nat.blt_eq] using hm
  have hh := of_decide_eq_true hd
  obtain ⟨hr,hb⟩ := h.mono a.2 39 le_rfl
  let q := degree a.2 39
  have he : B.h^d = B.h^q * B.h^(d-q).toNat := by
    rw [← zpow_natCast,← zpow_add₀ B.hn,Int.toNat_of_nonneg (sub_nonneg.mpr hh),add_sub_cancel]
  rw [mono_short y hm',he,← mul_assoc,mul_assoc (a.1:Ser) _ (B.h^q)]
  unfold single
  dsimp only
  split
  · rename_i hg
    intro _
    have hi : (3:ℚ) ≤ ((d-q).toNat:ℚ) := by exact_mod_cast (show 3 ≤ (d-q).toNat by unfold q; omega)
    have hy := w.law.ge_mul (w.mem.mp (w.reg.mul_mem (w.const (a.1:ℂ)) hr))
      (OrdGe.of_eq (w.law.pow B.hn (d-q).toNat))
    rw [map_intCast,zero_add] at hy
    simp only [Block.zero,Block.nil_val,Layer.J,map_zero,zero_mul,add_zero,sub_zero]
    exact Layer.Tail.of_gt (Higher.of_ge hy (by nlinarith [l.hi,B.pos]))
  exact ((Block.fits_num l X a.1).mul h.delta h.chi hb).mul h.delta h.chi
    ((Block.fits_step l X).pow h.delta h.chi _)

theorem row_eval {d : ℤ} {r : CPoly} (hr : r.all (guard d) = true) :
    Block.Fits l X (row p d r) (eval y r * B.h^d) := by
  induction r with
  | nil =>
    rw [row,eval_nil,zero_mul]
    exact Block.fits_zero _ _
  | cons a r ih =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hr
    rw [row,eval_cons,add_mul]
    exact (h.term_eval ha).add (ih hb)

theorem vanishes {d : ℤ} {r : CPoly} (hr : verified p d r = true) (he : eval y r = 0) :
    Gives X (row p d r).f 0 := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hr
  have ht := h.row_eval ha hb
  rw [he,zero_mul] at ht
  exact fun _ => ht.coef

end Input
end
end QS.ClockCurve.Curve.Branch
