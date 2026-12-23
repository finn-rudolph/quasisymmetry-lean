module

public import QS.Proofs.CoreZeroNormalize

/-! The lower-order rows of the amplitude equation and their transport.
A costly derivative is accounted for either by one more jet, with a
factor s, or by a bounded coefficient on the old jets. -/

@[expose] public section

namespace QS.CoreZero

open Asymptotics Filter

/-- The sign of a row and the relative phases of its summands are immaterial. -/
def TwoRows (f v w : Scalar) : Prop := ∃ x y : Scalar, f = x + y ∧ x =O[atTop] v ∧ y =O[atTop] w

theorem TwoRows.bound {f v w r : Scalar} (h : TwoRows f v w)
    (hv : v =O[atTop] r) (hw : w =O[atTop] r) : f =O[atTop] r := by
  obtain ⟨x, y, rfl, hx, hy⟩ := h
  exact Scale.add (hx.trans hv) (hy.trans hw)

namespace Trial

/-- q₀, q₁, q₂ are the jets of orders 14, 15, 16 after the same constant rescaling as S. For J,
the top angular derivative uses the undivided angular estimate. No harmonic dominance or shear
gain is assumed here. -/
structure Lower (r : Trial) (s q₀ q₁ q₂ : Scalar) : Prop where
  value : ∀ u, r.transverse u → r.U u =O[atTop] q₀
  first : ∀ u, r.transverse u → r.U' u =O[atTop] q₁
  curl : r.nl r.S =O[atTop] q₁
  angular : r.V =O[atTop] (q₀ * s)
  angular_first : TwoRows r.V' (q₁ * s) q₀
  mixed : ∀ u, r.transverse u → TwoRows (r.J u) (q₁ * s) q₀
  mixed_first : ∀ u, r.transverse u → TwoRows (r.J' u) (q₂ * s) q₁

theorem Lower.error {r : Trial} {s q₀ q₁ q₂ : Scalar}
    (h : r.Lower s q₀ q₁ q₂) (ha : r.a =O[atTop] s) (hs : s =O[atTop] (1 : Scalar))
    (h₂ : q₂ =O[atTop] (1 : Scalar)) (h₁ : q₁ =O[atTop] (r.a * r.a))
    (h₀ : q₀ =O[atTop] (r.a * r.a * (r.a * r.a))) : r.ErrorBounds s := by
  have aa := Scale.right ha (ha.trans hs)
  have small := h₀.trans (Scale.mul (Scale.refl _) aa)
  have middle := Scale.mul h₁ (Scale.refl s)
  exact ⟨fun u hu => (h.value u hu).trans h₀, fun u hu => (h.first u hu).trans h₁,
    h.curl.trans (h₁.trans (aa.trans hs)), h.angular.trans (Scale.mul h₀ (Scale.refl s)),
    h.angular_first.bound middle small, fun u hu => (h.mixed u hu).bound middle small,
    fun u hu => (h.mixed_first u hu).bound (Scale.left h₂ (Scale.refl s)) (h₁.trans aa)⟩

end Trial

namespace Background

theorem PointBounds.error {b : Background} {W : Set E3} {z : ℕ → E3}
    {δ t : ℕ → ℝ} {C D : ℝ} (h : b.PointBounds z t δ (b.amplitude ∘ z) D)
    (hg : b.Gain z δ C) (hc : b.Critical W (b.atPhase z t)) {v : Amplitudes}
    (hr : (b.trial (b.atPhase z t) v).Lower (b.sizes (b.atPhase z t))
      (b.relJet z (b.atPhase z t) 14) (b.relJet z (b.atPhase z t) 15)
      (b.relJet z (b.atPhase z t) 16)) :
    (b.trial (b.atPhase z t) v).ErrorBounds (b.sizes (b.atPhase z t)) := by
  obtain ⟨h₂, h₁, h₀⟩ := h.relative hg v
  exact hr.error (hg.small h.time v) hc.bounded h₂ h₁ h₀

end Background

end QS.CoreZero
