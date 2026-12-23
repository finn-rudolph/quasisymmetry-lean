module

public import QS.Lib.ClockCurveBranchIntegral
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! No exponent strictly between 3/2 and 5/2 other than two.
Choose a minimum only among the three actual residuals. -/

public section
namespace QS.ClockCurve.Curve.Branch

open LaurentSeries TaylorField IntermediateField ActiveClock MomentField

variable {u : Curve} {w : EndPlace u} {r L t : ℂ} {B : Base w}
variable (h : Frame B t r L)

theorem read_after {x : Ser} (l : Layer B) (hm : x ∈ u.E) {q : ℂ}
    (hq : q = 0 ∨ 2*w.o B.h < w.o l.e)
    (hx : OrdGe w.o (x-c q*B.h^2) (w.o l.e)) :
    ∃ a : ℂ, l.Tail (x-c a*l.e) ∧ Higher w.o (x-c q*B.h^2-c a*l.e) (w.o l.e) := by
  obtain ⟨a,ha⟩ := residue l.em l.ne
    (sub_mem hm (mul_mem (C_mem _ _) (pow_mem B.hm 2))) hx
  exact ⟨a,⟨q,hq,by rwa [sub_right_comm]⟩,ha⟩

theorem between {a b d : Ser} {α β : ℚ}
    (ha : Higher w.o a α) (hb : Higher w.o b α) (hd : Higher w.o d α)
    (hn : ¬ (OrdGe w.o a β ∧ OrdGe w.o b β ∧ OrdGe w.o d β)) :
    ∃ e, (e = a ∨ e = b ∨ e = d) ∧ e ≠ 0 ∧ α < w.o e ∧ w.o e < β ∧
      OrdGe w.o a (w.o e) ∧ OrdGe w.o b (w.o e) ∧ OrdGe w.o d (w.o e) := by
  classical
  let S : Finset Ser := ({a,b,d} : Finset Ser).erase 0
  have he (x : Ser) : x ∈ S ↔ x ≠ 0 ∧ (x = a ∨ x = b ∨ x = d) := by simp [S]
  have hm : S.Nonempty := by
    by_contra ht
    have hz (x : Ser) (h : x = a ∨ x = b ∨ x = d) : x = 0 := by
      by_contra h'
      exact ht ⟨x,(he x).mpr ⟨h',h⟩⟩
    exact hn ⟨Or.inl (hz _ (Or.inl rfl)),Or.inl (hz _ (Or.inr (Or.inl rfl))),
      Or.inl (hz _ (Or.inr (Or.inr rfl)))⟩
  obtain ⟨e,he',hl⟩ := Finset.exists_min_image S w.o hm
  obtain ⟨hne,hs⟩ := (he e).mp he'
  have hu {γ : ℚ} (hg : γ ≤ w.o e) (x : Ser) (hx : x = a ∨ x = b ∨ x = d) :
      OrdGe w.o x γ := by
    by_cases hz : x = 0
    · exact Or.inl hz
    exact Or.inr (hg.trans (hl x ((he x).mpr ⟨hz,hx⟩)))
  have hh {γ : ℚ} (hg : γ ≤ w.o e) := And.intro (hu hg a (Or.inl rfl))
    (And.intro (hu hg b (Or.inr (Or.inl rfl))) (hu hg d (Or.inr (Or.inr rfl))))
  refine ⟨e,hs,hne,?_,lt_of_not_ge (mt hh hn),hh le_rfl⟩
  apply Or.resolve_left (a := e = 0) _ hne
  rcases hs with rfl|rfl|rfl <;> assumption

include h in
theorem Frame.raise (checks : Check.Guards) (hg : u.g = -1/4) (q₁ q₂ q₃ : ℂ)
    {α β : ℚ} (hα : 3/2*w.o B.h ≤ α) (hβ : β ≤ 5/2*w.o B.h)
    (skip : (q₁ = 0 ∧ q₂ = 0 ∧ q₃ = 0 ∧ β ≤ 2*w.o B.h) ∨ 2*w.o B.h ≤ α)
    (hx : Higher w.o (rx B-c q₁*B.h^2) α)
    (hk : Higher w.o (rk B t L-c q₂*B.h^2) α)
    (hy : Higher w.o (ry B L-c q₃*B.h^2) α) :
    OrdGe w.o (rx B-c q₁*B.h^2) β ∧ OrdGe w.o (rk B t L-c q₂*B.h^2) β ∧
    OrdGe w.o (ry B L-c q₃*B.h^2) β := by
  by_contra hn
  obtain ⟨e,he,hne,lo,hi,h₁,h₂,h₃⟩ := between hx hk hy hn
  have h2 : w.o e ≠ 2*w.o B.h := by
    rcases skip with ⟨_,_,_,ht⟩ | ht <;> linarith
  have hem : e ∈ u.E := by
    rcases he with rfl|rfl|rfl
    · exact sub_mem (rx_mem _) (mul_mem (C_mem _ _) (pow_mem B.hm 2))
    · exact sub_mem (rk_mem _ _ _) (mul_mem (C_mem _ _) (pow_mem B.hm 2))
    exact sub_mem (ry_mem _ _) (mul_mem (C_mem _ _) (pow_mem B.hm 2))
  have cross : Higher w.o (B.h*B.m-c 0*e) (w.o e) := by
    rw [map_zero,zero_mul,sub_zero]
    by_cases hz : B.m = 0
    · left; rw [hz,mul_zero]
    right
    rw [w.law.mul _ _ B.hn hz,B.mo.resolve_left hz]
    linarith
  let l : Layer B := ⟨e,hne,hem,hα.trans_lt lo,hi.le.trans hβ,0,0,Or.inl ⟨rfl,h2⟩,cross⟩
  have hq : (q₁ = 0 ∨ 2*w.o B.h < w.o l.e) ∧ (q₂ = 0 ∨ 2*w.o B.h < w.o l.e) ∧
      (q₃ = 0 ∨ 2*w.o B.h < w.o l.e) := by
    rcases skip with ⟨h₁',h₂',h₃',_⟩|ht
    · exact ⟨Or.inl h₁',Or.inl h₂',Or.inl h₃'⟩
    exact ⟨Or.inr (ht.trans_lt lo),Or.inr (ht.trans_lt lo),Or.inr (ht.trans_lt lo)⟩
  obtain ⟨a,ha,ha'⟩ := read_after l (rx_mem B) hq.1 h₁
  obtain ⟨b,hb,hb'⟩ := read_after l (rk_mem B t L) hq.2.1 h₂
  obtain ⟨d,hd,hd'⟩ := read_after l (ry_mem B L) hq.2.2 h₃
  have hs : l.s = (↑(w.o e / w.o B.h) : ℂ) := by
    change ((-(w.o e/w.o u.z):ℚ):ℂ) = _
    rw [B.ho,div_neg]
  have hs₁ : 3/2 < w.o e/w.o B.h := (lt_div_iff₀ B.pos).mpr (hα.trans_lt lo)
  have hs₂ : w.o e/w.o B.h < 5/2 := (div_lt_iff₀ B.pos).mpr (hi.trans_le hβ)
  have hs₃ : w.o e/w.o B.h ≠ 2 := mt (div_eq_iff B.pos.ne').mp h2
  have hs₄ : l.s ≠ 2 := by rw [hs]; exact_mod_cast hs₃
  have hs₅ : 2*l.s-3 ≠ 0 := by
    rw [hs]; exact_mod_cast (show 2*(w.o e/w.o B.h)-3 ≠ 0 by linarith)
  have hs₆ : l.s-3 ≠ 0 := by rw [hs]; exact_mod_cast (show w.o e/w.o B.h-3 ≠ 0 by linarith)
  have hs₇ : l.s ≠ 0 := by rw [hs]; exact_mod_cast (show w.o e/w.o B.h ≠ 0 by linarith)
  obtain ⟨hxa,hkb,hyd⟩ := (h.read l ha hb hd).middle_zero checks hg rfl rfl hs₄ hs₅ hs₆ hs₇
  have nx := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) u.nn
  have aa : a = 0 := (div_eq_zero_iff.mp hxa).resolve_right nx
  have bb : b = 0 := (div_eq_zero_iff.mp hkb).resolve_right (div_ne_zero h.nt u.nn)
  have dd : d = 0 := (div_eq_zero_iff.mp hyd).resolve_right (div_ne_zero h.coeff.ng u.nn)
  simp only [aa,bb,dd,map_zero,zero_mul,sub_zero,show l.e = e from rfl] at ha' hb' hd'
  have hh : Higher w.o e (w.o e) := by rcases he with rfl|rfl|rfl <;> assumption
  exact lt_irrefl _ (hh.resolve_left hne)

end QS.ClockCurve.Curve.Branch
