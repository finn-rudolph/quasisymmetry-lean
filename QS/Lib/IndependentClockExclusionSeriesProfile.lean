module

public import QS.Lib.IndependentClockExclusionSeriesKinematics
public import QS.Lib.IndependentClockExclusionReality

/-! Scalar parameters of the fast ordinary expansion, mapped to
the residue field. No reality assumption on the remaining jet data. -/

@[expose] public section

namespace QS.ClockExclusion.Series

open ActiveClock

noncomputable section

variable {K : Type*} [Field K] (y : ℕ → K)

def E := y 27-y 25
def D := 2-4*y 25+2*y 27-y 37
def T := y 2*y 35+3*y 25+4*y 30

def x₁ := y (Series.code 0 0)
def v₁ := y (Series.code 1 0)
def u₂ := y (Series.code 2 1)

structure Early : Prop where
  q : ∀ j ≤ 2, Packed.Gives y (Q j) 0
  c : ∀ j ≤ 2, Packed.Gives y (CRow j) 0
  n : ∀ j ≤ 2, Packed.Gives y (N j) 0

structure FiniteRows : Prop extends Early y where
  q4 : ∀ j ≤ 6, Packed.Gives y (Q j) 0
  c4 : ∀ j ≤ 6, Packed.Gives y (CRow j) 0
  m6 : ∀ j ≤ 6, Packed.Gives y (M j) 0
  n5 : ∀ j ≤ 5, Packed.Gives y (N j) 0

theorem Equations.finite {y : ℕ → K} (h : Equations y) : FiniteRows y :=
  ⟨⟨fun j _ => h.q j,fun j _ => h.c j,fun j _ => h.n j⟩,fun j _ => h.q j,
    fun j _ => h.c j,fun j _ => h.m j,fun j _ => h.n j⟩

end
end QS.ClockExclusion.Series

namespace QS.ClockExclusion.Rapid

open ActiveClock MomentField Site Series

variable {u : Site} (w : Rapid u)

theorem env_profile {i : ℕ} {r : ℂ} (hi : 25 ≤ i) (hl : i < 39) (h : u.jets i = c r) :
    w.env i = u.constant r := by
  have he : w.input i = u.scalar r := Subtype.ext ((w.input_other (by omega)).trans h)
  rw [w.env_low hl,he]
  rfl

theorem b20 : w.env 25 = u.constant (u.d.profiles.b 2 0) :=
  w.env_profile le_rfl (by decide) (ActiveClock.taylor_const _ _)
theorem b11 : w.env 26 = u.constant u.B₁₁ :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem b02 : w.env 27 = u.constant (u.d.profiles.b 0 2) :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem c30 : w.env 28 = u.constant u.C₃₀ :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem c21 : w.env 29 = u.constant u.C₂₁ :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem c12 : w.env 30 = u.constant u.C₁₂ :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem curr : w.env 35 = u.constant u.d.profiles.I₂ :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)
theorem pp : w.env 37 = u.constant u.d.profiles.pp :=
  w.env_profile (by decide) (by decide) (ActiveClock.taylor_const _ _)

theorem e : Series.E w.env = u.constant u.offset := by
  rw [Series.E,w.b02,w.b20,← map_sub]; rfl

theorem profile : Series.D w.env = u.constant u.d₀ := by
  simp only [Series.D,w.b20,w.b02,w.pp,d₀,map_add,map_sub,map_mul,map_ofNat]

theorem correction : Series.T w.env = u.constant u.correction := by
  simp only [Series.T,w.b20,w.c12,w.curr,w.env2,Site.correction,Site.C₁₂,map_add,map_mul,map_ofNat]

theorem scalar_range {i : ℕ} (hi : 25 ≤ i) (hl : i < 39) :
    ∃ z : ℂ, w.env i = u.constant z := by
  obtain ⟨z,hz⟩ := w.input_fixed (.inr hi)
  rw [w.env_low hl,hz]
  exact ⟨_,rfl⟩

end QS.ClockExclusion.Rapid
