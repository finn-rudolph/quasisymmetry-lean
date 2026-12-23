module

public import QS.Lib.ClockCurveExclusionCurve
import QS.Lib.ActiveClockFieldRemoval
import QS.Lib.PressureRowModelVars
import QS.Proofs.PressureRows
import QS.Proofs.DiskRowsDelta
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Omit the newest modes using the exact increments in `PressureRows`.
These equalities are at the center. In particular no vanishing of the
equations near the center, nor of any of the four pairs, is assumed.
The common combination for the three-quarter case cancels the (4,4)
mode before taking any leading term. -/

@[expose] public section

namespace QS.ClockCurve.Curve

open Pressure ActiveClock Filter Topology
open scoped ContDiff

noncomputable section

variable (u : Curve)

/-- Taylor series of the columns with just the most recent modes omitted. -/
def baseC (m i : ℕ) := taylorAt (C (u.d.without (m - 1)) m i) u.s

def baseQ (m : ℕ) := taylorAt (Q (u.d.without (m - 1)) m) u.s

private theorem omit_at {f g v : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f u.s)
    (hg : ContDiffAt ℝ ∞ g u.s) (hz : taylorAt f u.s = 0)
    (a : ℝ) (he : ∀ l ∈ u.J, -(a * (f l - g l)) = v l) :
    c a * taylorAt g u.s = taylorAt v u.s := by
  have he' : (fun l => -a * (f l - g l)) =ᶠ[𝓝 u.s] v :=
    eventually_of_mem (u.hr.isOpen.mem_nhds u.hs) (fun l hl => by simpa only [neg_mul] using he l hl)
  rw [← taylor_congr he', taylor_const_mul, taylor_sub hf hg, hz, sub_eq_add_neg, zero_add,
    Complex.ofReal_neg, map_neg, neg_mul_neg]

private theorem baseC_eq {m i : ℕ} (hm : 2 ≤ m) (hm' : m ≤ u.lvl + 1) (hi : 2 ≤ i) (hi' : i < m)
    (a : ℝ) {v : ℝ → ℝ} (he : ∀ l ∈ u.J, -(a * deltaC u.d m i l) = v l) :
    c a * u.baseC m i = taylorAt v u.s :=
  u.omit_at ((disk_top u.hr u.hs u.lvl).C_mem hm' i).1
    ((disk_top (DiskRows.regular_without u.hr (m - 1)) u.hs u.lvl).C_mem hm' i).1
    ((u.rows.2 m hm hm').2 i hi hi') a he

private theorem baseQ_eq {m : ℕ} (hm : 2 ≤ m) (hm' : m ≤ u.lvl + 1)
    (a : ℝ) {v : ℝ → ℝ} (he : ∀ l ∈ u.J, -(a * deltaQ u.d m l) = v l) :
    c a * u.baseQ m = taylorAt v u.s :=
  u.omit_at ((disk_top u.hr u.hs u.lvl).Q_mem hm').1
    ((disk_top (DiskRows.regular_without u.hr (m - 1)) u.hs u.lvl).Q_mem hm').1
    (u.rows.2 m hm hm').1 a he

/-- Only the cubic sines enter C₄₂. The cosines enter C₄₃. -/
theorem base_four_columns :
    5 * u.baseC 4 2 = 9 * u.sinMode 3 3 - u.sinMode 3 1 ∧
    5 * u.baseC 4 3 = u.cosMode 3 1 - 3 * u.cosMode 3 3 := by
  have h := (PressureRows.proof.2 u.d u.J u.hr).cubic
  have h1 := smooth_pair u.hr u.hs (show 3 ≤ 4 by decide)
    (show TransportPairs.slot 3 1 by unfold TransportPairs.slot; decide)
  have h3 := smooth_pair u.hr u.hs (show 3 ≤ 4 by decide)
    (show TransportPairs.slot 3 3 by unfold TransportPairs.slot; decide)
  have h42 := u.baseC_eq (m := 4) (i := 2) (by decide) u.four_le le_rfl (by decide) 5
    (v := fun l => 9 * u.d.modes.b 3 3 l - u.d.modes.b 3 1 l) (by
      intro l hl; rw [(h l hl).2.1]; ring)
  have h43 := u.baseC_eq (m := 4) (i := 3) (by decide) u.four_le (by decide) (by decide) 5
    (v := fun l => u.d.modes.a 3 1 l - 3 * u.d.modes.a 3 3 l) (by
      intro l hl; rw [(h l hl).2.2]; ring)
  rw [taylor_sub (contDiffAt_const.mul h3.2) h1.2, taylor_const_mul] at h42
  rw [taylor_sub h1.1 (contDiffAt_const.mul h3.1), taylor_const_mul] at h43
  simp only [c, Complex.ofReal_ofNat, map_ofNat] at h42 h43
  exact ⟨h42, h43⟩

/-- Q₄ still sees the derivative contribution of the solved fourth pivot. -/
theorem base_four_q :
    5 * u.baseQ 4 = (-2) * u.p * (u.cosMode 3 1 + 9 * u.cosMode 3 3) -
      4 * c u.n * (u.sinMode 3 1 + 9 * u.sinMode 3 3) := by
  have h := (PressureRows.proof.2 u.d u.J u.hr).cubic
  have h1 := smooth_pair u.hr u.hs (show 3 ≤ 4 by decide)
    (show TransportPairs.slot 3 1 by unfold TransportPairs.slot; decide)
  have h3 := smooth_pair u.hr u.hs (show 3 ≤ 4 by decide)
    (show TransportPairs.slot 3 3 by unfold TransportPairs.slot; decide)
  have hp := (PressureRowModel.contDiffOn_pD u.hr).contDiffAt (u.hr.isOpen.mem_nhds u.hs)
  have hq := u.baseQ_eq (m := 4) (by decide) u.four_le 5
    (v := fun l => (-2) * (u.d.pD l * (u.d.modes.a 3 1 l + 9 * u.d.modes.a 3 3 l)) -
      (4 * u.d.profiles.n) * (u.d.modes.b 3 1 l + 9 * u.d.modes.b 3 3 l)) (by
      intro l hl; rw [(h l hl).1]; ring)
  rw [taylor_sub (contDiffAt_const.mul (hp.mul (h1.1.add (contDiffAt_const.mul h3.1))))
    (contDiffAt_const.mul (h1.2.add (contDiffAt_const.mul h3.2))),
    taylor_const_mul, taylor_const_mul, taylor_mul hp (h1.1.add (contDiffAt_const.mul h3.1)),
    taylor_add h1.1 (contDiffAt_const.mul h3.1), taylor_add h1.2 (contDiffAt_const.mul h3.2),
    taylor_const_mul, taylor_const_mul] at hq
  simp only [c, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, map_ofNat, map_neg,
    map_mul, ← mul_assoc] at hq
  exact hq

/-- The two columns used in all four bounded-spin cases. -/
theorem base_five_columns (h6 : u.lvl = 4) :
    u.baseC 5 2 = 4 * u.sinMode 4 4 ∧
    3 * u.baseC 5 4 = u.sinMode 4 2 - 2 * u.sinMode 4 4 := by
  have h := (PressureRows.proof.2 u.d u.J u.hr).quartic
  have h2 := smooth_pair u.hr u.hs (show 4 ≤ 4 by decide)
    (show TransportPairs.slot 4 2 by unfold TransportPairs.slot; decide)
  have h4 := smooth_pair u.hr u.hs (show 4 ≤ 4 by decide)
    (show TransportPairs.slot 4 4 by unfold TransportPairs.slot; decide)
  have h52 := u.baseC_eq (m := 5) (i := 2) (by decide) (by omega) le_rfl (by decide) 1
    (v := fun l => 4 * u.d.modes.b 4 4 l) (by intro l hl; rw [(h l hl).2.1]; ring)
  have h54 := u.baseC_eq (m := 5) (i := 4) (by decide) (by omega) (by decide) (by decide) 3
    (v := fun l => u.d.modes.b 4 2 l - 2 * u.d.modes.b 4 4 l) (by
      intro l hl; rw [(h l hl).2.2.2]; ring)
  rw [taylor_const_mul] at h52
  rw [taylor_sub h2.2 (contDiffAt_const.mul h4.2), taylor_const_mul] at h54
  simp only [c, Complex.ofReal_ofNat, Complex.ofReal_one, map_ofNat, map_one, one_mul] at h52 h54
  exact ⟨h52, h54⟩

/-- The half-speed and three-quarter tests can cancel (4,4) identically. -/
theorem base_five_cancel (h6 : u.lvl = 4) :
    u.baseC 5 2 + 6 * u.baseC 5 4 = 2 * u.sinMode 4 2 := by
  obtain ⟨h, g⟩ := u.base_five_columns h6
  linear_combination h + 2 * g

/-- The unit-speed test retains the entire (4,4) increment. -/
theorem base_five_unit (h6 : u.lvl = 4) :
    u.baseC 5 2 - 3 * u.baseC 5 4 = 6 * u.sinMode 4 4 - u.sinMode 4 2 := by
  obtain ⟨h, g⟩ := u.base_five_columns h6
  linear_combination h - g

end

end QS.ClockCurve.Curve
