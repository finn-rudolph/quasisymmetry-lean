module

public import QS.Lib.ParticularConicCenter
public import QS.Lib.ParticularConicRates
import QS.Lib.PressureRowModelVars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! From the two signed germ relations to the circle and the tilt and
torsion identities on a regular open subarc. -/

@[expose] public section

namespace QS.ParticularConic

open PressureRowModel Filter Topology
open scoped ContDiff

noncomputable section

/-- Choose the frequency once from the fixed profiles. -/
theorem frequency (r : PressureProfiles) (hn : r.n ≠ 0) :
    ∃ a w : ℝ, (a = 1 ∨ a = 2) ∧ w ≠ 0 ∧ r.n = a * w ∧
      w = (1 - (ratio r : ℝ)) * r.n := by
  rcases ratio_cases r with h | h
  · exact ⟨1, r.n, Or.inl rfl, hn, by ring, by rw [h]; norm_num⟩
  refine ⟨2, r.n / 2, Or.inr rfl, div_ne_zero hn two_ne_zero, by ring, ?_⟩
  rw [h]
  push_cast
  ring

def Fits (d : PressureData) (a w s : ℝ) : Prop :=
  OnCircle d.kSq w s ∧ d.σ s = (deriv d.k s / d.k s) / w ∧
  d.τ s = d.profiles.I₂ + (1 - a) * center d.kSq w s * w - w / d.kSq s

private theorem tilt {k k' σ n b w : ℝ} (hk : k ≠ 0) (hw : w ≠ 0)
    (hwb : w = (1 - b) * n) (hp : k' / k + -n * σ = b * (-n * σ)) :
    σ = (k' / k) / w ∧ 2 * k * k' = 2 * w * k ^ 2 * σ := by
  have he : σ * w = k' / k := by rw [hwb]; linear_combination -hp
  refine ⟨(eq_div_iff hw).mpr he, ?_⟩
  have hh := (eq_div_iff hk).mp he
  rw [← hh]
  ring

private theorem circle {k x x' Y n b a w A V V' : ℝ} (hk : k ≠ 0) (hn : n ≠ 0)
    (hw : w ≠ 0) (han : n = a * w) (hwb : w = (1 - b) * n)
    (hy : n * Y = -b * shift k x n)
    (hx : x' = x ^ 2 + n ^ 2 * (1 - ((k ^ 2) ^ 2)⁻¹) + 2 * n * Y / k ^ 2)
    (hv : V = -(k ^ 2 * x) / n) (hd : V' = -(2 * w * V * x + k ^ 2 * x') / n)
    (ha : A = k ^ 2 + V' / (2 * w)) :
    2 * k ^ 2 * A = (k ^ 2) ^ 2 + V ^ 2 + 1 ∧
    Y = n / k ^ 2 + (1 - a) * A * w - w / k ^ 2 := by
  have he : x' = w / n * (x ^ 2 + n ^ 2 - n ^ 2 / (k ^ 2) ^ 2) := by
    rw [hx, hwb, mul_div_cancel_right₀ _ hn, mul_assoc (2 : ℝ) n Y, hy]
    unfold shift energy
    field_simp
    ring
  have hA : 2 * k ^ 2 * A = (k ^ 2) ^ 2 + V ^ 2 + 1 := by
    rw [ha, hd, he, hv]
    field_simp
    ring
  refine ⟨hA, ?_⟩
  have heA : shift k x n = n ^ 2 * (A - 1 / k ^ 2) := by
    unfold shift energy
    rw [hv] at hA
    field_simp at hA ⊢
    linarith
  have hY : Y = -(b * n) * (A - 1 / k ^ 2) := by
    apply mul_left_cancel₀ hn
    rw [hy, heA]
    ring
  rw [hY, show b * n = n - w by rw [hwb]; ring, han]
  ring

variable {d : PressureData} {U : Set ℝ} {a w b s : ℝ}

theorem sqRate (h : d.RegularOn U) (hs : s ∈ U) :
    HasDerivAt d.kSq (2 * d.k s * deriv d.k s) s := by
  simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using!
    (differentiableAt_k h hs).hasDerivAt.fun_pow 2

theorem speed_ne (h : d.RegularOn U) (hw : w ≠ 0) (hs : s ∈ U) (hd : deriv d.k s ≠ 0) :
    speed d.kSq w s ≠ 0 := by
  rw [speed, (sqRate h hs).deriv]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (k_ne h hs)) hd)
    (mul_ne_zero two_ne_zero hw)

private theorem patchSpeed (h : d.RegularOn U) (hw : w ≠ 0)
    (hwb : w = (1 - b) * d.profiles.n) (hs : s ∈ U) (hp : d.pD s = b * d.x s) :
    d.σ s = (deriv d.k s / d.k s) / w ∧ speed d.kSq w s = -(d.kSq s * d.x s) / d.profiles.n := by
  obtain ⟨h1, h2⟩ := tilt (k' := deriv d.k s) (σ := d.σ s) (k_ne h hs) hw hwb hp
  refine ⟨h1, ?_⟩
  rw [speed, (sqRate h hs).deriv, h2, PressureData.x, PressureData.kSq]
  field_simp [h.transverse]

theorem patchFits (h : d.RegularOn U) (hr : d.RatesOn U) (hw : w ≠ 0)
    (ha : d.profiles.n = a * w) (hwb : w = (1 - b) * d.profiles.n)
    (hrel : ∀ t ∈ U, d.pD t = b * d.x t ∧
      d.profiles.n * d.Yc t = -b * shift (d.k t) (d.x t) d.profiles.n)
    (hs : s ∈ U) : Fits d a w s := by
  have hh := h.isOpen.mem_nhds hs
  have hx := ((contDiffOn_x h).differentiableOn (by simp)).differentiableAt hh
  have hv : speed d.kSq w =ᶠ[𝓝 s] fun t => -(d.kSq t * d.x t) / d.profiles.n :=
    eventually_of_mem hh (fun t ht => (patchSpeed h hw hwb ht (hrel t ht).1).2)
  have hK := rate_K (sqRate h hs).differentiableAt hw
  have hV := (((hK.fun_mul hx.hasDerivAt).neg).div_const d.profiles.n).congr_of_eventuallyEq hv
  obtain ⟨hsig, he⟩ := patchSpeed h hw hwb hs (hrel s hs).1
  obtain ⟨hcircle, hy⟩ := circle (A := center d.kSq w s) (k_ne h hs) h.transverse hw ha hwb
    (hrel s hs).2 (hr s hs).2 he hV.deriv rfl
  refine ⟨hcircle, hsig, ?_⟩
  unfold PressureData.Yc at hy
  rw [show d.k s ^ 2 = d.kSq s from rfl] at hy
  linarith only [hy]

end

end QS.ParticularConic
