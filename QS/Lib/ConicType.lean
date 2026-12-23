module

public import QS.Defs.PressureConic

public section

namespace QS.PressureData

variable {d : PressureData} {J : Set ℝ} {a A ω l₀ : ℝ}

/-- The conics of `ParticularConics` are exactly those of type one or two. -/
theorem hasConicOn_iff :
    d.HasConicOn J a A ω l₀ ↔ (a = 1 ∨ a = 2) ∧ d.HasConicTypeOn J a A ω l₀ := by
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, ha.imp_right Or.inl, h⟩
  · rintro ⟨ha, _, h⟩
    exact ⟨ha, h⟩

end QS.PressureData
