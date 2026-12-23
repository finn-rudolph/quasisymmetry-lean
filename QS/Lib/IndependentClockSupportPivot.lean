module

public import QS.Lib.IndependentClockSupportMotion
public import QS.Lib.IndependentClockSupportRank
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Compare the highest occupied logarithm at any first failure.
Only the jet equations and Q,C,M enter. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

variable {i : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] {a : p.Pair M} {c : Chart a} {w : Window a.b}
  {R T : M} {x y : World M} {ep : u.EndPoint}

def Vanishes (x : World M) (i : ℕ) (n : ℤ) := ∀ k, entry x i n k = 0

theorem descend (step : ∀ k, entry x i n (k+1) = 0 → entry y i n (k+1) = 0 →
    entry y i n (k+1+1) = 0 → entry x i n k = 0 ∧ entry y i n k = 0) : Vanishes x i n ∧ Vanishes y i n := by
  obtain ⟨_,d,hd⟩ := Expansion.support x i
  obtain ⟨_,e,he⟩ := Expansion.support y i
  have hh (k : ℕ) : entry x i n k = 0 ∧ entry y i n k = 0 ∧ entry y i n (k+1) = 0 := by
    by_cases h : k ≤ d+e
    · induction h using Nat.decreasingInduction with
      | self => exact ⟨hd _ _ (.inr (by omega)),he _ _ (.inr (by omega)),he _ _ (.inr (by omega))⟩
      | of_succ j _ ih => obtain ⟨hx,hy⟩ := step j ih.1 ih.2.1 ih.2.2; exact ⟨hx,hy,ih.2.1⟩
    exact ⟨hd _ _ (.inr (by omega)),he _ _ (.inr (by omega)),he _ _ (.inr (by omega))⟩
  exact ⟨fun k => (hh k).1,fun k => (hh k).2.1⟩

theorem Near.shrink (h : Near s x R) (hv : Vanishes x i n)
    (le : ∀ ⦃j m⦄, s.P j m → (j = i → m = n → False) → w.J j m) :
    Small w (x - scalar R) := by
  intro j m k he
  apply le (h he)
  rintro rfl rfl
  rw [read_sub,hv k,s.read,sub_zero] at he
  contradiction

theorem Leading.regular (h : Leading c s R T) (le : ∀ ⦃j m⦄, s.P j m → w.S j m) :
    Regular c w := by
  have hg {x : World M} {A : M} (h : Near s x A) : Good w x := by
    have hh : Good w (x-scalar A) := Fits.mono h le
    simpa only [sub_add_cancel] using hh.add (.const A)
  exact ⟨hg h.x,hg h.v,hg h.spin⟩

variable [CharZero M]

theorem Leading.tilt (h : Leading c s R T) (reg : Regular c w) (miss : ¬w.J i n)
    (h2 : freq a R i n ≠ 2) : Vanishes (c.y 4) i n := by
  have hz := (tick c w).shift a.e
  have hh := ((hz.mul (hz.good.pow 3)).sub
    (((hz.left (Good.num 2)).mul reg.spin).mul (reg.usual 3 (by decide) (by decide))))
  rw [← pow_succ' _ 3] at hh
  suffices Vanishes (c.y 4) i n ∧ Vanishes (c.y 4) i n from this.1
  apply descend
  intro k hk _ _
  have he := h.riccati k
  rw [hk,zero_add,Fits.out hh miss] at he
  have hz' := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h2)
  exact ⟨hz',hz'⟩

theorem Leading.kernel (h : Leading c s R T) (rows : Rows c w) (miss : ¬w.J i n)
    (hx : Vanishes (c.y 4) i n)
    (he : 2*shift a-1+2*R-2*T^2+8*R*T^2 = 0)
    (k : ℕ) (hu : entry (c.y 5) i n (k+1) = 0) (hv : entry (c.y 12) i n (k+1) = 0)
    (hv' : entry (c.y 12) i n (k+1+1) = 0) :
    Core.Kernel R T (freq a R i n) (pressure a) (entry (c.y 5) i n k)
      (entry (c.y 12) i n k) := by
  let S := freq a R i n
  let U := entry (c.y 5) i n k
  let V := entry (c.y 12) i n k
  have hu₀ : Var s k (c.y 5) (1-R) U := ⟨h.v,rfl⟩
  have ht₀ : Var s k (c.y 12) T V := ⟨h.spin,rfl⟩
  have hd : Var s k (c.y 6) 0 (S*U) := by
    rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm]
    exact ⟨h.act h.v,by rw [h.read h.v,hu,add_zero]⟩
  have hv₁ : Var s k (c.y 13) (-R*T) (Core.v₁ R T S U V) := by
    refine ⟨h.jet₁,?_⟩
    rw [show c.y 13 = _ from c.equations.spin 0 (by decide),h.spin_read h.spin,hv,hx,
      add_zero,sub_zero]
    rfl
  have ha : Var s k (c.y 14) (R^2*T) (Core.v₂ R T S U V) := by
    refine ⟨h.jet₂,?_⟩
    rw [show c.y 14 = _ from c.equations.spin 1 (by decide),h.spin_read h.jet₁,hv₁.read,
      show c.y 13 = _ from c.equations.spin 0 (by decide),h.spin_read h.spin (k+1),hv,hu,
      hv',hx,hx]
    simp only [Core.v₂,Core.v₁,S,U,V]
    ring
  have hq := Fits.out rows.q miss k
  have hc := Fits.out rows.curl miss k
  have hm := Fits.out rows.m miss k
  rw [Core.read_q hu₀ hd ht₀.sq (ht₀.mul hv₁) (ht₀.mul ha) hv₁.sq] at hq
  rw [Core.read_c hu₀ hd ht₀ hv₁ ha] at hc
  rw [Core.read_m hu₀ hd ht₀.sq (ht₀.mul hv₁) (ht₀.mul ha) hv₁.sq] at hm
  exact Core.kernel_of_rows he hq hc hm

end
end QS.ClockExclusion.Support
