module

public import QS.Proofs.PlaceMixturePull
import QS.Lib.CertSum

/-! All but at most two values of the parameter give actual zeros
of the scalar pullback. This removes Laurent fields and valuations
from the three remaining algebraic tests. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin.Pull

open Cert Rows Formula Face
open scoped LaurentSeries WithZero

noncomputable section

def point (e : ℕ → ℂ) (r V a k t z : ℂ) (i : ℕ) :=
  (vector i).val (args e r V a k t z)

def sample (e : ℕ → ℂ) (r V a M : ℂ) (R : CPoly) : Prop :=
  ∀ t : ℂ, t*(t-V)-V*M ≠ 0 → ∃ k z : ℂ, k ≠ 0 ∧
    a*k^2 = t*(t-V)-V*M ∧ z^2 = t*(1-t)+M ∧ eval (point e r V a k t z) R = 0

structure Parameters (e : ℕ → ℂ) (r g a V M : ℂ) : Prop where
  na : a ≠ 0
  nm : M ≠ 0
  nv : V ≠ 0
  v1 : V ≠ 1
  square : a^2 = M^2*V*(V-1)
  inv : e 2*e 3 = 1
  ng : g ≠ 0
  b11 : e 26 = 0
  c03 : e 31 = e 29
  j2 : e 32 = 0
  slot : e 34 = 0

variable {F : IntermediateField ℂ ℂ⸨X⸩} {k x p Y t z : F} {h : Curve F k}
  {e : ℕ → ℂ} {r g a V M : ℂ} {v : Valuation F ℤᵐ⁰}
  {u : ℕ → F} {w : ℕ → ℂ}

theorem formula_limit (hv : IsPlace v) (hu : ∀ i, HasLimit v (u i) (w i)) (f : Formula) :
    HasLimit v (f.val u) (f.val w) := by
  induction f with
  | c i => simpa [val] using limit_const v (i:ℂ)
  | x i => exact hu i
  | add f g hf hg => exact hf.add hg
  | mul f g hf hg => exact hf.mul hg hv

theorem poly_limit (hv : IsPlace v) (hu : ∀ i, HasLimit v (u i) (w i)) (R : CPoly) :
    HasLimit v (eval u R) (eval w R) := by
  induction R with
  | nil => simp [HasLimit]
  | cons e R ih =>
    rw [eval_cons,eval_cons]
    have hc : HasLimit v (e.1:F) (e.1:ℂ) := by
      simpa only [map_intCast] using limit_const v (e.1:ℂ)
    exact (hc.mul (limit_mono hv hu e.2) hv).add ih

theorem regular_sq {y : F} (hy : v (y^2) ≤ 1) : v y ≤ 1 := by
  rw [map_pow] at hy
  by_contra! h
  exact hy.not_gt (one_lt_pow₀ h (by decide))

theorem take (l : Last h x p Y t z e r g a V M)
    {R : CPoly} (he : eval (jet h x p Y e) R = 0) : sample e r V a M R := by
  intro T hT
  obtain ⟨v,hv,ht⟩ := h.takes l.sine.moves T
  have h₀ := (ht.mul (ht.sub (limit_const v V)) hv).sub (limit_const v (V*M))
  rw [← l.sine.curvature] at h₀
  have h₁ := ((limit_const v a).inv hv l.sine.na).mul h₀ hv
  rw [inv_mul_cancel_left₀ ((map_ne_zero (algebraMap ℂ F)).mpr l.sine.na)] at h₁
  obtain ⟨K,hK⟩ := h.residue hv (regular_sq (h₁.reg hv))
  have hs := ((limit_const v a).mul (hK.pow hv 2) hv).unique h₀ hv
  have hk : K ≠ 0 := by intro hh; apply hT; rw [← hs,hh]; ring
  have h₂ := (ht.mul ((limit_const v 1).sub ht) hv).add (limit_const v M)
  rw [map_one,← l.sine.circle] at h₂
  obtain ⟨Z,hZ⟩ := h.residue hv (regular_sq (h₂.reg hv))
  refine ⟨K,Z,hk,hs,(hZ.pow hv 2).unique h₂ hv,?_⟩
  have hl (i) : HasLimit v (args e r V a k t z i) (args e r V a K T Z i) := by
    unfold args
    split <;> first | exact hK | exact hK.inv hv hk | exact ht | exact hZ | simp only [Algebra.algebraMap_self_apply]; exact limit_const _ _
  have hw (i) : HasLimit v (jet h x p Y e i) (point e r V a K T Z i) := by
    rw [← specialize l]
    exact formula_limit hv hl (vector i)
  have hc := poly_limit hv hw R
  rw [he] at hc
  exact hc.unique (limit_zero.mpr (by simp)) hv

theorem parameters (l : Last h x p Y t z e r g a V M) : Parameters e r g a V M :=
  ⟨l.sine.na,l.sine.nm,l.sine.nv,l.sine.v1,l.sine.square,l.inv,l.ng,l.b11,l.c03,l.j2,l.slot⟩

end
end QS.PressurePlace.LiftJet.Spin.Pull
