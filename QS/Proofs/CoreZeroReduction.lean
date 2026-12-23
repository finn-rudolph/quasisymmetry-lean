module

public import QS.Proofs.CoreZeroArcs
public import QS.Proofs.CoreZeroTrace
public import QS.Proofs.CoreZeroPrincipal
import QS.Proofs.CircleTubeOrbit
import Mathlib.Tactic.Choose

/-! Reduction of `ZeroHessianRotation`. None of the estimates below assume that
the speed is nonzero throughout the punctured neighborhood, that
the pressure is nonconstant or that a primitive jet is visible.
Only the selected arcs are required to have nonzero speed. -/

@[expose] public section

namespace QS.CoreZero.Background

open Set Asymptotics Filter

variable (b : Background)

/-- A critical orbit sequence with initial points in the domain of the fit. -/
structure Departing (W : Set E3) (z : ℕ → E3) : Prop where
  base : ∀ j, z j ∈ W
  active : ∀ j, b.active (z j)
  crit : b.CriticalOrbits W z

/-- Consequence needed from the critical orbit descent. -/
def Descent (W : Set E3) : Prop :=
  ∀ z, b.Departing W z → ∃ n δ C, b.Gain (fun j => z (j + n)) δ C

/-- Three independent estimates for the coefficients constructed
by the three-degree pressure elimination. -/
structure Estimates (W : Set E3) (w : Coeff) : Prop where
  expansion : b.Expansion W w
  lower : ∀ z, b.Departing W z → ∀ t, Phases t →
    let p := b.atPhase z t
    (b.trial p (b.normalized w z p)).Lower (b.sizes p)
      (b.relJet z p 14) (b.relJet z p 15) (b.relJet z p 16)
  natural : ∀ z, b.Departing W z → ∀ δ C, b.Gain z δ C → ∀ t, Phases t →
    let p := b.atPhase z t
    (b.trial p (b.normalized w z p)).Covariant (b.sizes p)
  drift : ∀ p, b.Critical W p → ∀ v : Amplitudes,
    (b.trial p {v with Ω := fun _ => w.Ω}).Drift (b.sizes p) (w.A ∘ p)

variable {b} {W : Set E3} {z : ℕ → E3} {w : Coeff} {t : ℝ}

theorem Estimates.no_gain (h : b.Estimates W w) (hw : b.Ready W) (ht : b.Traces W)
    (hz : b.Departing W z) {δ : ℕ → ℝ} {C : ℝ} (hg : b.Gain z δ C) : False := by
  obtain ⟨t, D, _, hp⟩ := hg.pick
  let p := b.atPhase z t
  let v := b.normalized w z p
  have hc : b.Critical W p := hz.crit _ hp.time
  have law : (b.trial p v).Law :=
    hp.law hw hc fun j => h.expansion.local_eq _ (hz.base j) _ (hc.mem j).1
  have principal := h.expansion.principal (z := z) hw hc (hg.shear_nonzero hp.time v)
    (hg.small hp.time v) (h.natural z hz δ C hg t hp.time) (h.drift p hc v)
  obtain ⟨_, tr⟩ := ht p hc v
  exact Trial.contact_false b.fill b.core (hc.contact hw v) tr law principal
    (hp.error hg hc (h.lower z hz t hp.time))

theorem Departing.tail (h : b.Departing W z) (n : ℕ) :
    b.Departing W (fun j => z (j + n)) :=
  ⟨fun _ => h.base _, fun _ => h.active _, h.crit.tail n⟩

theorem contradiction (hw : b.Ready W) (hn : b.NoShell t)
    (arcs : ∃ D c, b.Arcs W t D c) (rigid : b.InactiveRigid W t) (prop : b.Propagates W t)
    (desc : b.Descent W) (tr : b.Traces W) (amp : ∃ w, b.Estimates W w) : False := by
  obtain ⟨D, c, hc⟩ := arcs
  choose v hv active using fun j => (hc.each j).exists_active hn rigid prop
  let z := fun j => c j (v j)
  have hd : b.Departing W z :=
    ⟨fun j => ((hc.each j).range _ (hv j)).1, active, hc.uniform v hv⟩
  obtain ⟨n, δ, C, hg⟩ := desc z hd
  obtain ⟨w, he⟩ := amp
  exact he.no_gain hw tr (hd.tail n) hg

theorem reduce (join : NonzeroPairingJoin) (res : ResonantAzimuthal)
    (ranks : PrimitiveRanks) (defect : AngularDefect) (singular : SingularDefectBounds)
    (exclude : ∀ (b : Background) W t, b.Ready W → b.NoShell t → False) :
    ZeroHessianRotation := by
  intro U Γ B p s I fill Φ K Ψ A a F₀ A₀ Ψ₀ core o e r circle flat rank
  let b : Background := ⟨U, Γ, B, p, s, I, Φ, K, Ψ, A, a, F₀, A₀, Ψ₀, o, e, r,
    fill, core, circle, flat, rank⟩
  obtain ⟨t, ht, pos⟩ := exists_pairing_pos fill core
  by_cases shell : Shell U Γ s I K t
  · exact near_of_shell join fill core circle flat pos shell
  · obtain ⟨W, hw⟩ := b.exists_ready ranks defect singular
    exact (exclude b W t hw ⟨ht, pos, shell, dense_of_no_shell res fill core shell⟩).elim

end QS.CoreZero.Background
