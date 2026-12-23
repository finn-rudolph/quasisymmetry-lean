module

public import QS.Lib.IndependentClockSupportUnit
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Sharper information inside the open interval (0,1). At half
speed the resonance fixes the rate, not the clock order. It affects
only spin. At full speed only order 3/5 with nonzero spin can occur. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

variable {i : ℕ} {n : ℤ} {u : Site} {f : u.Fibre} {p : f.Watch} {ep : u.EndPoint}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a}

def Resonant (ep : u.EndPoint) (a : p.Pair M) (i : ℕ) (n : ℤ) :=
  (ep.speed = 1 ∧ ep.spin ≠ 0 ∧ order a.b n = 3/5) ∨
  (ep.speed = 1/2 ∧ ep.spin = 0 ∧ order a.b n - (i:ℚ)/a.e/2 = 1/2)

theorem Given.below (g : Given c ep) (i : ℕ) (hn : 0 < n) (hl : n < a.b) :
    Quiet c i n ∨ Resonant ep a i n := by
  by_cases he : Resonant ep a i n
  · exact .inr he
  have hs : Start c ep (sectionAt i a.bp hn hl) := Band.start g.half
  have hb : (0:ℚ) < a.b := by exact_mod_cast a.bp
  have hp : 0 < order a.b n := div_pos (by exact_mod_cast hn) hb
  have ho := order_lt a.bp hl
  have hx := Leading.tilt hs (w := unitWindow) ⟨g.regular.x,g.regular.v,g.regular.spin⟩
    hl.not_ge (g.pivot ho.le)
  left
  apply g.quiet hs g.subunit hl.not_ge hx ho
  intro q hq _ h
  have hfull (hr : ep.speed = 1) : order a.b n = q := by
    rw [hr] at hq
    have hh : ((order a.b n):M) = q := by simpa [freq,order] using hq
    exact_mod_cast hh
  rcases h with ⟨hr,_,rfl⟩|⟨hr,ht,rfl⟩|⟨hr,ht,rfl⟩
  · exact hp.ne' (hfull hr)
  · apply he
    refine .inr ⟨hr,ht,?_⟩
    rw [hr] at hq
    have hh : ((order a.b n - (i:ℚ)/a.e/2:ℚ):M) = ((1/2:ℚ):M) := by
      simp only [freq,map_div₀,map_one,map_ofNat,map_ratCast] at hq
      unfold order
      push_cast at hq ⊢
      linear_combination hq
    exact_mod_cast hh
  exact he (.inl ⟨hr,ht,hfull hr⟩)

/-- At zero spin Q gives the speed pivot even when the spin column
resonates. The two higher spin log coefficients need not vanish. -/
theorem Given.zero_speed (g : Given c ep) (ht : ep.spin = 0)
    (i : ℕ) (hn : 0 < n) (hl : n < a.b) : Vanishes (c.y 5) i n := by
  let s := sectionAt i a.bp hn hl
  have h : Leading c s (incl a ep.speed) (incl a ep.spin) := Band.start g.half
  rw [ht,map_zero] at h
  let S := freq a (incl a ep.speed) i n
  have hp : S-3 ≠ 0 := by
    obtain ⟨q,hq,hq',_⟩ := g.rate i n
    have hs := hq'.trans_lt (order_lt a.bp hl)
    unfold S
    rw [hq,map_ratCast]
    exact sub_ne_zero.mpr (by exact_mod_cast (show q ≠ 3 by linarith))
  suffices Vanishes (c.y 5) i n ∧ Vanishes (c.y 5) i n from this.1
  apply descend
  intro k hk _ _
  have hx : Var s k (c.y 5) (1-incl a ep.speed) (entry (c.y 5) i n k) := ⟨h.v,rfl⟩
  have hd : Var s k (c.y 6) 0 (S*entry (c.y 5) i n k) := by
    rw [show c.y 6 = c.D (c.y 5) from (c.equations.speed 0 (by decide)).symm]
    exact ⟨h.act h.v,by rw [h.read h.v,hk,add_zero]⟩
  have hy : Var s k (c.y 12) 0 (entry (c.y 12) i n k) := ⟨h.spin,rfl⟩
  have hv : Var s k (c.y 13) _ (entry (c.y 13) i n k) := ⟨h.jet₁,rfl⟩
  have ha : Var s k (c.y 14) _ (entry (c.y 14) i n k) := ⟨h.jet₂,rfl⟩
  have he := Fits.out g.subunit.q (i := i) (n := n) hl.not_ge k
  rw [Core.read_q hx hd hy.sq (hy.mul hv) (hy.mul ha) hv.sq] at he
  unfold Core.dq at he
  have hz : entry (c.y 5) i n k = 0 := by
    apply mul_left_cancel₀ hp
    linear_combination he/2
  exact ⟨hz,hz⟩

end
end QS.ClockExclusion.Support
