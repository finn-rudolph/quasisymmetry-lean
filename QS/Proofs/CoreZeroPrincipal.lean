module

public import QS.Proofs.CoreZeroRegular
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! Separate the principal coefficients of the amplitude equation from the
estimates on their angular derivatives. No quantitative lower bound
on the shear is used in this step. -/

@[expose] public section

namespace QS.CoreZero

open Filter Topology Asymptotics Set
open scoped ContDiff

noncomputable section

namespace Trial

variable (r : Trial)

/-- Derivatives of H = Ω(K), keeping the slot u fixed. -/
def dh (u : ℕ → E3) := r.val fun j p => fderiv ℝ (flowSlot r.Ω r.K j) p (u j)
def dh' (u : ℕ → E3) := r.diff fun j p => fderiv ℝ (flowSlot r.Ω r.K j) p (u j)

/-- Lie derivatives of the principal form in Cartan's formula. -/
def lie (u : ℕ → E3) := r.dh u - r.W u
def lie' (u : ℕ → E3) := r.dh' u - r.W' u

/-- Angular derivative estimates. The Lie derivatives require less than a fourth-power bound here. -/
structure Covariant (s : Scalar) : Prop where
  shear : r.T =O[atTop] (r.a * r.a)
  shearL : r.T' =O[atTop] (r.a * r.a)
  form : ∀ u, r.transverse u → r.lie u =O[atTop] s
  formL : ∀ u, r.transverse u → r.lie' u =O[atTop] s

/-- These are estimates of ordinary spatial derivatives. In the
second, differentiation of P = −i eΨ / b uses one cubic slot. -/
structure Drift (s A : Scalar) : Prop where
  first : ∀ u, r.transverse u → (r.dh u - A * r.y u) =O[atTop] s
  second : ∀ g : Scalar, s =O[atTop] g → r.y r.N =O[atTop] g → r.z =O[atTop] g →
    ∀ u, r.transverse u → (r.dh' u - A * r.m u) =O[atTop] g

end Trial

namespace Background

variable (b : Background)

/-- Form of the amplitude equation needed on a tube. The direction action on L is
specified modulo the shear. The restriction of Ω(K) − A λ here is
only at LΨ = 0. No choice of signs or numerical scaling of the principal coefficients is
needed beyond nonvanishing of both limiting coefficients. -/
structure Expansion (W : Set E3) (w : Coeff) : Prop where
  local_eq : ∀ z ∈ W, ∀ x ∈ W, AmplitudeAt (shear b.B) (b.amplitude z) w.Ω (w.S z) x
  regular : ∀ x ∈ b.Γ, ContDiffAt ℝ ∞ w.Ω x
  coef : ∀ x ∈ b.Γ, ContDiffAt ℝ ∞ w.A x
  unit : ∀ x ∈ b.Γ, w.A x ≠ 0
  leading : ∀ x ∈ b.Γ, w.Ω x (normal b.B x) ≠ 0
  direction : ∃ d : E3 → ℂ, (∀ x ∈ b.Γ, ContinuousAt d x) ∧ ∀ x ∈ W,
    w.Ω x (binormal b.B x) - Complex.I * w.Ω x (normal b.B x) = d x * shear b.B x
  angular : ∃ k : E3 → ℂ, (∀ x ∈ b.Γ, ContinuousAt k x) ∧ ∀ x ∈ W,
    fderiv ℝ b.Ψ x (binormal b.B x) = 0 →
    w.Ω x (b.K x) - w.A x * shear b.B x = k x * ↑(fderiv ℝ b.Ψ x (normal b.B x))

variable {b} {w : Coeff} {W : Set E3} {z p : ℕ → E3}

theorem Expansion.principal (e : b.Expansion W w) (hw : b.Ready W)
    (hc : b.Critical W p) :
    let r := b.trial p (b.normalized w z p)
    (∀ᶠ j in atTop, r.a j ≠ 0) → r.a =O[atTop] b.sizes p →
    r.Covariant (b.sizes p) → r.Drift (b.sizes p) (w.A ∘ p) →
    r.Principal (b.sizes p) (b.normalD p b.Ψ) (w.A ∘ p) := by
  intro r ne small cov dr
  let A := w.A ∘ p
  have ha : A =O[atTop] (1 : Scalar) := hc.regular fun x hx => (e.coef x hx).continuousAt
  have hf : ∀ x ∈ b.Γ, ContinuousAt w.Ω x := fun x hx => (e.regular x hx).continuousAt
  have hz : r.z =O[atTop] (1 : Scalar) := hc.shear_y (r := b.normalized w z p) (Or.inr rfl)
  have hd : (r.H - A * r.a) =O[atTop] (b.normalD p b.Ψ) := by
    obtain ⟨k, hk, hk'⟩ := e.angular
    have eq : r.H - A * r.a = (k ∘ p) * b.normalD p b.Ψ :=
      funext fun j => hk' _ (hc.mem j).1 (hc.level j)
    rw [eq]
    exact Scale.left (hc.regular hk) (Scale.refl _)
  have hh : (r.H' - A * r.z) =O[atTop] b.sizes p := dr.first r.L (Or.inr rfl)
  refine ⟨ne, small, hc.bounded, fun _ hu => hc.shear_y hu, fun _ hu => hc.shear_m hu,
    cov.shear, cov.shearL, hc.unit (fun x hx => (e.coef x hx).continuousAt) e.unit,
    ?_, ?_, ?_, hc.principal_curl e.regular, ?_, ?_, ?_, hd, hh, ?_, ?_⟩
  · exact hc.unit (f := fun x => w.Ω x (normal b.B x))
      (fun x hx => (hf x hx).clm_apply (smooth_normal hx).continuousAt) e.leading
  · intro u hu
    exact hc.apply hf (slot_le hu)
  · intro u hu
    exact hc.apply_diff (u := u) (v := r.L) e.regular (slot_le hu) (fun _ => norm_binormal _ _)
  · obtain ⟨d, hd, hd'⟩ := e.direction
    have eq : r.F r.L - (fun _ : ℕ => Complex.I) * r.F r.N = (d ∘ p) * r.a :=
      funext fun j => hd' _ (hc.mem j).1
    rw [eq]
    exact Scale.left (hc.regular hd) (Scale.refl _)
  · have hb := Scale.add (hd.trans (hc.contact hw (b.normalized w z p)).normal) (Scale.left ha small)
    rw [sub_add_cancel] at hb
    exact hb
  · have hb := Scale.add (hh.trans hc.bounded) (Scale.left ha hz)
    rw [sub_add_cancel] at hb
    exact hb
  · intro u hu
    have hb := Scale.sub (dr.first u hu) (cov.form u hu)
    unfold Trial.lie at hb
    rw [sub_sub_sub_cancel_left] at hb
    exact hb
  · intro g hs hn hl u hu
    have hb := Scale.sub (dr.second g hs hn hl u hu) ((cov.formL u hu).trans hs)
    unfold Trial.lie' at hb
    rw [sub_sub_sub_cancel_left] at hb
    exact hb

end Background

end

end QS.CoreZero
