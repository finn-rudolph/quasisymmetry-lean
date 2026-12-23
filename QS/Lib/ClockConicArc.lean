module

public import QS.Lib.ClockCurveExclusionCasesP5
public import QS.Defs.PressureConic
public import QS.Lib.ParticularConicPatch
import QS.Lib.ParticularConicOscillator
import QS.Lib.ParticularConicTaylor
import QS.Proofs.MomentFieldChain
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.NormNum

/-! The difference of two fixed profile coefficients fixes the same
conic slope at every active center. We can therefore take constant
terms pointwise and use the real circle and oscillator lemmas of `ParticularConics`. -/

@[expose] public section

namespace QS.ClockCurve

open ParticularConic PressureRowModel Filter
open scoped ContDiff LaurentSeries

noncomputable section

def slope (d : PressureData) : ℝ := d.profiles.b 0 2 - d.profiles.b 2 0 + 1/2

def Relations (d : PressureData) (s : ℝ) :=
  d.pD s = slope d * d.x s ∧
  d.profiles.n * d.Yc s = -slope d * shift (d.k s) (d.x s) d.profiles.n

theorem Curve.slope_eq (u : ClockCurve.Curve) : (slope u.d : ℂ) = u.Δ + 1/2 := by
  simp [slope, Curve.Δ]

-- The Taylor product rule for the same shift used in ParticularConicAt.
private theorem shift_jet {k x : ℝ → ℝ} {s : ℝ} (hk : ContDiffAt ℝ ∞ k s) (h0 : k s ≠ 0)
    (hx : ContDiffAt ℝ ∞ x s) (n : ℝ) :
    jet s (fun t => shift (k t) (x t) n) =
      shift (jet s k) (jet s x) (algebraMap ℝ ℂ⸨X⸩ n) := by
  unfold shift energy
  simp (disch := solve | simp [h0] | fun_prop (disch := simp [h0])) only
    [jet_add, jet_sub, jet_mul, jet_pow, jet_div, jet_const, map_ofNat]

theorem Curve.relations (u : ClockCurve.Curve) (h : u.Conic (slope u.d)) :
    Relations u.d u.s := by
  have hh := u.hr.isOpen.mem_nhds u.hs
  have he := shift_jet (u.hr.curvature.contDiffAt hh) (k_ne u.hr u.hs)
    ((contDiffOn_x u.hr).contDiffAt hh) u.d.profiles.n
  have hp := h.speed
  have hy := h.tilt
  simp only [Curve.p, Curve.x, Curve.k, Curve.n, Curve.Y, jet_eq, c,
    ← PeriodicMoment.laurent_algebraMap_real] at hp hy
  rw [← jet_const_mul] at hp
  rw [← he, ← map_neg, ← jet_const_mul, ← jet_const_mul] at hy
  exact ⟨jet_value hp, jet_value hy⟩

theorem geometry {d : PressureData} {J : Set ℝ} (hne : J.Nonempty) (hj : IsPreconnected J)
    (hr : d.RegularOn J) (hd : ∀ s ∈ J, deriv d.k s ≠ 0) (h5 : Pressure.P5 d J)
    (hrel : ∀ s ∈ J, Relations d s) {a w : ℝ} (ha : a = 1 ∨ a = 2 ∨ a = 4/3)
    (hw : w ≠ 0) (hn : d.profiles.n = a * w) (hb : w = (1 - slope d) * d.profiles.n) :
    ∃ A l₀, d.HasConicTypeOn J a A w l₀ := by
  have hfit : ∀ t ∈ J, Fits d a w t :=
    fun _ ht => patchFits hr (ratesOn_of_riccatiOn hr h5.1.1) hw hn hb hrel ht
  have hK : ContDiffOn ℝ ∞ d.kSq J := hr.curvature.pow 2
  have hpos (t : ℝ) (ht : t ∈ J) : 0 < d.kSq t := pow_pos (hr.positive t ht) _
  obtain ⟨A, hA⟩ := commonCenter hK hr.isOpen hj hw (fun t ht => (hpos t ht).ne')
    (fun U hu hne _ _ => by
      obtain ⟨s, hs⟩ := hne
      exact .inr ⟨s, hs, eventually_of_mem (hr.isOpen.mem_nhds (hu hs))
        (fun t ht => (hfit t ht).1)⟩)
  obtain ⟨s, hs⟩ := hne
  obtain ⟨ha', _, l₀, hl⟩ := oscillator hK hr.isOpen hj hw hA hs (hpos s hs)
    (speed_ne hr hw hs (hd s hs)) (hfit s hs).1
  refine ⟨A, l₀, ha, ha', hw, hn, fun t ht => ⟨hl t ht, ?_⟩⟩
  have h := (hfit t ht).2
  rwa [hA t ht] at h

end

end QS.ClockCurve
