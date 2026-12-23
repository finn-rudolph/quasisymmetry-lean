module

public import QS.Defs.BoozerDisk
public import QS.Defs.CoreAction

/-! Units, action and full leaf coverage in statements/DefiniteBoozerDisk.md. -/

@[expose] public section

namespace QS

open scoped ContDiff

noncomputable section


/-- A change of field and length units. -/
structure DiskScale where
  b₀ : ℝ
  d : ℝ

namespace DiskScale

def dilate (a : DiskScale) (x : E3) : E3 := a.d • x

def original (a : DiskScale) (y : E3) : E3 := a.d⁻¹ • y

def field (a : DiskScale) (B : E3 → E3) (y : E3) : E3 :=
  a.b₀⁻¹ • B (a.original y)

def pressure (a : DiskScale) (p : E3 → ℝ) (y : E3) : ℝ :=
  p (a.original y) / a.b₀ ^ 2

def primitive (a : DiskScale) (Ψ : E3 → ℝ) (y : E3) : ℝ :=
  a.d ^ 2 * Ψ (a.original y) / a.b₀

end DiskScale

open BoozerDisk

/-- The disk describes the same axis, action, primitive and full small
leaves, in the new units. The sign ε refers to the primitive Hessian. -/
structure CoversCore (U Γ : Set E3) (s : E3 → ℝ) (I : Set ℝ)
    (Φ : ℝ → E3 → E3) (K : E3 → E3) (Ψ : E3 → ℝ) (F₀ A₀ ε : ℝ)
    (a : DiskScale) (d : BoozerDisk) : Prop where
  strength_pos : 0 < a.b₀
  length_pos : 0 < a.d
  strength : a.b₀ ^ 2 = F₀
  speed : d.g = a.d * A₀ / a.b₀
  core : Set.range d.axis = a.dilate '' Γ
  action : ∀ z ∈ d.disk, ∀ l t : ℝ,
    d.X (l + d.g * t, z) = a.dilate (Φ t (a.original (d.X (l, z))))
  generator : ∀ y ∈ d.domain, d.g • d.Xl y = a.dilate (K (a.original (d.X y)))
  primitive : ∀ y ∈ d.domain, ∀ v : ℝ × ℝ × ℝ,
    fderiv ℝ (a.primitive Ψ ∘ d.X) y v =
      d.w (ψ y.2) * (y.2.1 * v.2.1 + y.2.2 * v.2.2)
  sign : ∀ h ∈ d.fluxes, 0 < ε * d.w h
  leaves : ∃ t₀ ∈ I, ∃ t : ℝ → ℝ, StrictMonoOn t (Set.Ioo 0 d.δ) ∧
    Set.BijOn t (Set.Ioo 0 d.δ) (I ∩ Set.Iio t₀) ∧
    ∀ h ∈ Set.Ioo 0 d.δ,
      d.X '' {y ∈ d.domain | ψ y.2 = h} = a.dilate '' leaf (U \ Γ) s (t h)

end

end QS
