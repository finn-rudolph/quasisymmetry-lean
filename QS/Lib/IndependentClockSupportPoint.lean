module

public import QS.Lib.IndependentClockSupportPivot
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Local consequence of the two minors. Cast the rational rate only
after choosing the specified chart. -/

@[expose] public section

namespace QS.ClockExclusion.Support

open Expansion (World entry)
open Site Site.Fibre Site.Fibre.Watch

noncomputable section

variable {i : ℕ} {n : ℤ} {s : Probe i n} {u : Site} {f : u.Fibre} {p : f.Watch}
  {M : Type} [Field M] [CharZero M] {a : p.Pair M} {c : Chart a} {ep : u.EndPoint}
  {w : Window a.b}

structure Given (c : Chart a) (ep : u.EndPoint) : Prop where
  place : p.Realizes ep
  speeds : Speed ep.speed (ep.spin^2)
  rank : LowRank ep.speed (ep.spin^2)

def Start (c : Chart a) (ep : u.EndPoint) (s : Probe i n) :=
  Leading c s (incl a ep.speed) (incl a ep.spin)

def Quiet (c : Chart a) (i : ℕ) (n : ℤ) :=
  Vanishes (c.y 4) i n ∧ Vanishes (c.y 5) i n ∧ Vanishes (c.y 12) i n

theorem Given.chi (g : Given c ep) : 2*shift a-1+2*incl a ep.speed -
    2*(incl a ep.spin)^2+8*incl a ep.speed*(incl a ep.spin)^2 = 0 := by
  let := p.char
  have he := (p.conditions g.place.2.2.1 g.place.2.2.2).tilt
  simpa only [shift,incl,RingHom.comp_apply,map_add,map_mul,map_ofNat,map_sub,map_pow,
    map_zero,map_one] using congrArg a.j he

omit [CharZero M] in
theorem Given.rational (g : Given c ep) :
    ∃ r : ℚ, ep.speed = r ∧ r ≤ 1 := by
  cases g.speeds with
  | full h => exact ⟨1,by simpa using h,le_rfl⟩
  | half h _ => exact ⟨1/2,by simpa using h,by norm_num⟩
  | thirds h _ => exact ⟨2/3,by simpa using h,by norm_num⟩
  | sixteenths h _ => exact ⟨7/16,by simpa using h,by norm_num⟩

def order (b : ℕ) (n : ℤ) := (n:ℚ)/b

theorem Given.rate (g : Given c ep) (i : ℕ) (n : ℤ) :
    ∃ q : ℚ, freq a (incl a ep.speed) i n = incl a (q:ℂ) ∧ q ≤ order a.b n ∧
      (ep.speed = 1 → q = order a.b n) ∧
      (ep.speed = 1/2 → q = order a.b n → i = 0) := by
  obtain ⟨r,hr,hl⟩ := g.rational
  refine ⟨order a.b n+(r-1)*(i/(a.e:ℚ)),?_,?_,?_,?_⟩
  · rw [hr]
    simp [order,freq]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hl) (by positivity))
  · intro h
    have hh : r = 1 := by exact_mod_cast hr.symm.trans h
    rw [hh,sub_self,zero_mul,add_zero]
  intro h he
  have hh : r ≠ 1 := by intro hh; rw [hh] at hr; norm_num [hr] at h
  have hz := (mul_eq_zero.mp (add_eq_left.mp he)).resolve_left (sub_ne_zero.mpr hh)
  have he' : (a.e:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr a.ep.ne'
  exact_mod_cast (div_eq_zero_iff.mp hz).resolve_right he'

theorem Given.pivot (g : Given c ep) (hn : order a.b n ≤ 1) :
    freq a (incl a ep.speed) i n ≠ 2 := by
  obtain ⟨q,hq,hl,_⟩ := g.rate i n
  rw [hq,map_ratCast]
  exact_mod_cast (show q ≠ 2 by linarith)

theorem Given.quiet (g : Given c ep) (h : Start c ep s)
    (rows : Rows c w) (miss : ¬w.J i n) (hx : Vanishes (c.y 4) i n)
    (hn : order a.b n < 1)
    (exclude : ∀ q : ℚ, freq a (incl a ep.speed) i n = incl a (q:ℂ) →
      q ≤ order a.b n →
      ((ep.speed = 1 ∧ ep.spin = 0 ∧ q = 0) ∨ (ep.speed = 1/2 ∧ ep.spin = 0 ∧ q = 1/2) ∨
       (ep.speed = 1 ∧ ep.spin ≠ 0 ∧ q = 3/5)) → False) : Quiet c i n := by
  obtain ⟨q,hq,hl,_⟩ := g.rate i n
  refine ⟨hx,descend ?_⟩
  intro k hu hv hv'
  have he := Leading.kernel h rows miss hx g.chi k hu hv hv'
  rw [hq] at he
  by_contra ht
  have hor : entry (c.y 5) i n k ≠ 0 ∨ entry (c.y 12) i n k ≠ 0 := by tauto
  exact exclude q hq hl (he.below g.speeds g.rank (hl.trans_lt hn) hor)

theorem Given.low (g : Given c ep) (h : Start c ep s)
    (rows : Rows c w) (miss : ¬w.J i n) (hx : Vanishes (c.y 4) i n)
    (hn : order a.b n < 3/5)
    (h₀ : ep.speed = 1 → ep.spin = 0 → order a.b n ≠ 0)
    (h₁ : ep.speed = 1/2 → order a.b n ≤ 1/2 ∧ (order a.b n = 1/2 → i ≠ 0)) :
    Quiet c i n := by
  apply g.quiet h rows miss hx (by linarith)
  intro q hq hl ha
  obtain ⟨q',hq',_,hf,hh⟩ := g.rate i n
  have he : q' = q := by exact_mod_cast (incl a).injective (hq'.symm.trans hq)
  subst q'
  rcases ha with ⟨hr,ht',hz⟩|⟨hr,_,hq'⟩|⟨_,_,ht⟩
  · exact h₀ hr ht' ((hf hr).symm.trans hz)
  · have hq'' := le_antisymm (h₁ hr).1 (hq' ▸ hl : 1/2 ≤ order a.b n)
    exact (h₁ hr).2 hq'' (hh hr (hq'.trans hq''.symm))
  linarith

end
end QS.ClockExclusion.Support
