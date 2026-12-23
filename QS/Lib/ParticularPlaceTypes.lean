module

public import QS.Lib.ParticularPlaceCompare
public import QS.Lib.ParticularPlaceTiltGlobal
public import QS.Lib.ParticularPlaceSpin
public import QS.Lib.ParticularPlaceFast

/-! The remaining types after discarding simultaneous linear tilt and
spin and the ratio −7/16. All profile quantities are shared. -/

@[expose] public section

namespace QS.PressurePlace.Pole

open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩}

noncomputable section

def B (p : PressureProfiles) (v : Valuation F ℤᵐ⁰) (x L Y : F) :=
  BoundedInfinity v p x L Y ∧
    (Full (delta p) (dCoef p) (Hcoef p) (Ccoef p) ∨ Half (delta p) (Ccoef p))

def Fst (p : PressureProfiles) (v : Valuation F ℤᵐ⁰) (k x L Y : F) :=
  FastProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) ∧
    v x ≤ 1 ∧ v Y ≤ 1 ∧ ∃ y : ℂ, HasLimit v (L / k) y ∧ y ^ 2 = -1 / 4

def Lin (p : PressureProfiles) (v : Valuation F ℤᵐ⁰) (k x L Y : F) (y : ℂ) :=
  TiltProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) y ∧
    v Y ≤ 1 ∧ ∃ a : ℂ, a ^ 2 = y ∧ HasLimit v (x / k) a ∧ HasLimit v (L / k) a

def Sp (p : PressureProfiles) (v : Valuation F ℤᵐ⁰) (k x L Y : F) (r g : ℂ) :=
  SpinProfile (delta p) (dCoef p) (Hcoef p) (Ccoef p) r g ∧
    ∃ J t : ℂ, J ^ 2 = -1 ∧ HasLimit v x (J * p.n) ∧ HasLimit v L (J * p.n * r) ∧
      HasLimit v (Y / k) t ∧ t ^ 2 = g

def Cases (p : PressureProfiles) (v : Valuation F ℤᵐ⁰) (k x L Y : F) :=
  B p v x L Y ∨ Fst p v k x L Y ∨ (∃ y, Lin p v k x L Y y) ∨ ∃ r g, Sp p v k x L Y r g

/-- A condition at all poles. -/
def All (k : F) (f : Valuation F ℤᵐ⁰ → Prop) :=
  ∀ v, IsPlace v → 1 < v k → f v

/-- A condition at one pole. -/
def SomeAt (k : F) (f : Valuation F ℤᵐ⁰ → Prop) :=
  ∃ v, IsPlace v ∧ 1 < v k ∧ f v

variable {p : PressureProfiles} {k x L Y : F}

theorem choice
    (ht : All k fun v => Cases p v k x L Y)
    (hb : SomeAt k (fun v => B p v x L Y ∧ Half (delta p) (Ccoef p)) →
      (SomeAt k fun v => Fst p v k x L Y) ∨ (SomeAt k fun v => ∃ y, Lin p v k x L Y y) → False)
    (hm : SomeAt k (fun v => Fst p v k x L Y) →
      SomeAt k (fun v => ∃ y, Lin p v k x L Y y) → False) :
    (All k fun v => BoundedInfinity v p x L Y) ∨ (All k fun v => Fst p v k x L Y) ∨
      (∃ y, All k fun v => Lin p v k x L Y y) ∨ ∃ r g, All k fun v => Sp p v k x L Y r g := by
  by_cases hs : SomeAt k fun v => ∃ r g, Sp p v k x L Y r g
  · obtain ⟨_, _, _, r, g, h⟩ := hs
    refine .inr (.inr (.inr ⟨r, g, fun v hv hk => ?_⟩))
    rcases ht v hv hk with h' | h' | ⟨_, h'⟩ | ⟨r', g', h'⟩
    · exact (h.1.bounded h'.2).elim
    · exact (h.1.fast h'.1).elim
    · exact (h.1.tilt h'.1).elim
    obtain ⟨rfl, rfl⟩ := h.1.unique h'.1
    exact h'
  by_cases hf : SomeAt k fun v => Fst p v k x L Y
  · refine .inr (.inl fun v hv hk => ?_)
    rcases ht v hv hk with h | h | h | h
    · obtain ⟨w, hw, hwk, h'⟩ := hf
      rcases h.2 with full | half
      · exact (full.fast h'.1).elim
      exact (hb ⟨v, hv, hk, h, half⟩ (.inl ⟨w, hw, hwk, h'⟩)).elim
    · exact h
    · exact (hm hf ⟨v, hv, hk, h⟩).elim
    · exact (hs ⟨v, hv, hk, h⟩).elim
  by_cases hl : SomeAt k fun v => ∃ y, Lin p v k x L Y y
  · obtain ⟨w, hw, hwk, y, h'⟩ := hl
    refine .inr (.inr (.inl ⟨y, fun v hv hk => ?_⟩))
    rcases ht v hv hk with h | h | ⟨y', h⟩ | h
    · rcases h.2 with full | half
      · exact (full.tilt h'.1).elim
      exact (hb ⟨v, hv, hk, h, half⟩ (.inr ⟨w, hw, hwk, y, h'⟩)).elim
    · exact (hf ⟨v, hv, hk, h⟩).elim
    · obtain rfl := h'.1.unique h.1
      exact h
    · exact (hs ⟨v, hv, hk, h⟩).elim
  left
  intro v hv hk
  rcases ht v hv hk with h | h | h | h
  · exact h.1
  · exact (hf ⟨v, hv, hk, h⟩).elim
  · exact (hl ⟨v, hv, hk, h⟩).elim
  · exact (hs ⟨v, hv, hk, h⟩).elim

end

end QS.PressurePlace.Pole
