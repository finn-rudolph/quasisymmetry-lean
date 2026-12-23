module

public import QS.Lib.IndependentClockExclusionHeavyEnd
public import QS.Lib.IndependentClockExclusionTests
public import QS.Lib.IndependentClockExclusionReality
public import QS.Lib.IndependentClockExclusionStationEnd
public import QS.Lib.IndependentClockExclusionSquareEnd
public import QS.Lib.IndependentClockExclusionResonanceRead
import QS.Lib.ClockColumnApplication
import QS.Lib.ClockOppositeApplication
import QS.Lib.ClockSquareApplication
import Mathlib.Tactic.NormNum

/-! The remaining two-stage comparison statements. All equations refer
to the same Site. In particular the extra motion in dimension three,
every earlier oscillator and both cubic inputs are retained. -/

public section

namespace QS.ClockExclusion.Site

open ActiveClock MomentField Corner

variable {u : Site}

/-- Slow case at a clock endpoint with the extra tilt projection. The terminal N comparison includes
the real profiles. -/
theorem slow_limits (h : u.Slow) (hy : OrdGe u.o u.Y (-1)) :
    ∃ e : u.EndPoint, Residue e.speed (e.spin^2) ∧
      ∃ (f : u.Fibre) (p : f.Watch), p.Realizes e := by
  obtain ⟨f⟩ := h.fibre hy
  obtain ⟨o,ho⟩ := f.second_order
  let p : f.Watch := ⟨o,ho⟩
  obtain ⟨e,he,hp⟩ := p.limits
  exact ⟨e,he,f,p,hp⟩

/-- The corner comparison hypotheses supplied to the coefficient tests. -/
structure ChartAt (e : u.EndPoint) : Prop where
  slow : u.Slow
  spin : OrdGe u.o u.Y (-1)
  rate : u.vanishes e.ν (u.P/c (orientation e.rev*u.N) + c e.speed)
  speeds : Speed e.speed (e.spin^2)
  rank : LowRank e.speed (e.spin^2)
  place : ∃ (f : u.Fibre) (p : f.Watch), p.Realizes e

variable {e : u.EndPoint} {A B : ℂ}

/-- Matrix and projection through t order one. Use Z²t for the first growing amplitude A, and also
Zt for full speed and nonzero T. The latter source includes the tilt response at Zt. -/
theorem first_column (h : ChartAt e) (p : u.Polar e.rev 1 A B) :
    FirstTest e.speed e.spin (u.d₀-3*orientation e.rev*u.B₁₁) := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Support.charts h.place h.speeds h.rank
  exact Column.first_test g p

/-- Second pair alone at Z³t. Include the fourth row at full speed. The original source in Q,C,M,N
is (0,-1/2,-12T,12T/5) at full speed. Both cubic inputs start at Z degree at least four. -/
theorem second_column (h : ChartAt e) (ha : ¬u.present 1 1) (p : u.Polar e.rev 2 A B) :
    SecondTest e.speed e.spin := by
  -- The first pair can contribute at Z²t only, even when present.
  clear ha
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Support.charts h.place h.speeds h.rank
  exact Column.second_test g p

/-- At Z⁰t² and then Zt² the tilt coefficient is log-independent by Riccati. Only 1+1 could enter
nonlinearly and both factors would have positive Z degree. At Zt² the contribution of the
first growing mode vanishes when the Z⁰t² tilt is zero. -/
theorem opposite_window (h : ChartAt e) (p : u.Polar e.rev 1 A B)
    (hr : e.speed = 1) (hg : e.spin^2 = -1)
    (hd : u.d₀-3*orientation e.rev*u.B₁₁ = 26/3) :
    Resonance.Test (e.spin*u.N*B) := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Support.charts h.place h.speeds h.rank
  exact Opposite.Full.response ⟨g,hr,hg⟩ p hd

theorem opposite_column (h : ChartAt e) (p : u.Polar e.rev 1 A B)
    (hr : e.speed = 1) (hg : e.spin^2 = -1)
    (hd : u.d₀-3*orientation e.rev*u.B₁₁ = 26/3) :
    OppositeAtTwo (e.spin*u.N*B) :=
  (opposite_window h p hr hg hd).response

/-- For the second pair at Z⁶t² it suffices to bound the Z degrees
of potential complementary orders through 3/2. -/
theorem half_window (h : ChartAt e) (ha : ¬u.present 1 1) (p : u.Polar e.rev 2 A B)
    (hr : e.speed = 1/2) (hg : e.spin = 0) : Square.Response true u.N A := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Support.charts h.place h.speeds h.rank
  exact ClockSquare.response (h := true) g ha p hr hg

/-- Second pair. Coefficient of Z⁶t² log², allowing logarithms in both dimensions. -/
theorem full_window (h : ChartAt e) (ha : ¬u.present 1 1) (p : u.Polar e.rev 2 A B)
    (hr : e.speed = 1) (hg : e.spin = 0) : Square.Response false u.N A := by
  obtain ⟨_,_,_,_,_,_,_,_,g⟩ := Support.charts h.place h.speeds h.rank
  exact ClockSquare.response (h := false) g ha p hr hg

theorem half_square (h : ChartAt e) (ha : ¬u.present 1 1) (p : u.Polar e.rev 2 A B)
    (hr : e.speed = 1/2) (hg : e.spin = 0) : ∃ v y, HalfZero u.N A v y :=
  (half_window h ha p hr hg).half u.N_ne

theorem full_square (h : ChartAt e) (ha : ¬u.present 1 1) (p : u.Polar e.rev 2 A B)
    (hr : e.speed = 1) (hg : e.spin = 0) : ∃ v y, FullZero u.N A v y :=
  (full_window h ha p hr hg).full u.N_ne

theorem ChartAt.first (h : ChartAt e) (ha : u.present 1 1) : False := by
  obtain ⟨A,B,p⟩ := u.polar e.rev (.inl rfl) ha
  obtain ⟨hr,hg,hd⟩ := (first_column h p).endpoints h.speeds
  have hn : e.spin ≠ 0 := by intro he; rw [he] at hg; norm_num at hg
  exact mul_ne_zero (mul_ne_zero hn u.N_ne) p.neg (opposite_column h p hr hg hd).test

theorem ChartAt.second (h : ChartAt e) (ha : ¬u.present 1 1) (hb : u.present 2 2) :
    False := by
  obtain ⟨A,B,p⟩ := u.polar e.rev (.inr rfl) hb
  obtain ⟨hr|hr,hg⟩ := (second_column h ha p).endpoints h.speeds
  · obtain ⟨v,y,he⟩ := half_square h ha p hr hg
    exact he.impossible p.pos
  obtain ⟨v,y,he⟩ := full_square h ha p hr hg
  exact he.impossible p.pos

theorem Slow.impossible (h : u.Slow) : False := by
  have hy := slow_spin h
  obtain ⟨e,he,hp⟩ := slow_limits h hy
  have hh : ChartAt e := ⟨h,hy,e.slopeSign,he.speed,low_rank _ _,hp⟩
  exact hh.second hh.first (u.data.pairs.resolve_left hh.first)

end QS.ClockExclusion.Site
