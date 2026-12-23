module

public import QS.Proofs.QuarticRigidityLower
public import QS.Proofs.QuarticRigidityConstancy
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The four affected rows, including both real phases of each harmonic.
The constant-geometry case needs only the two even columns. -/

public section

namespace QS.Quartic

open Pressure

variable {J : Set ℝ} {d : PressureData}

theorem regular_without (h : d.RegularOn J) : (d.without 4).RegularOn J := by
  refine ⟨h.isOpen, h.transverse, h.positive, h.curvature, h.torsion, h.tilt, ?_⟩
  intro j m hj hslot
  by_cases h4 : j = 4
  · subst j
    simp only [PressureData.without, TransportPairs.OscillatesOn, TransportPairs.without,
      ite_true]
    refine ⟨contDiffOn_const, contDiffOn_const, fun l _ => ?_⟩
    simp
  · simpa only [PressureData.without, TransportPairs.OscillatesOn, TransportPairs.without,
      ite_eq_right h4] using h.modes j m hj hslot

theorem particular_without (h : d.ParticularThrough J 3) :
    (d.without 4).ParticularThrough J 4 := by
  intro j m hj hslot l hl
  by_cases h4 : j = 4
  · simp [PressureData.without, TransportPairs.without, h4]
  · simpa only [PressureData.without, TransportPairs.without, ite_eq_right h4] using
      h j m (by omega) hslot l hl

/-- Particular rows forced by P6. No change of profile, gauge or shear. -/
structure Forcing (d : PressureData) (J : Set ℝ) : Prop where
  c52 : ∀ l ∈ J, C (d.without 4) 5 2 l = 4 * d.modes.b 4 4 l
  c53 : ∀ l ∈ J, C (d.without 4) 5 3 l = (2 * d.modes.a 4 2 l - 8 * d.modes.a 4 4 l) / 3
  c54 : ∀ l ∈ J, C (d.without 4) 5 4 l = (d.modes.b 4 2 l - 2 * d.modes.b 4 4 l) / 3
  q5 : ∀ l ∈ J, Q (d.without 4) 5 l =
    -(4 * d.pD l * (d.modes.a 4 2 l + 4 * d.modes.a 4 4 l) +
      8 * d.profiles.n * (d.modes.b 4 2 l + 5 * d.modes.b 4 4 l)) / 3

theorem forcing (h6 : P6 d J) (hi : HasIncrementsOn d J) : Forcing d J := by
  have ht (l : ℝ) (hl : l ∈ J) := hi.quartic l hl
  simp only [deltaQ, deltaC, show 5 - 1 = 4 from rfl] at ht
  constructor <;> intro l hl <;>
    obtain ⟨ha, hb, hc, hd⟩ := h6.2 l hl <;>
    obtain ⟨hq, h2, h3, h4⟩ := ht l hl
  · linarith only [ha, h2]
  · linarith only [hb, h3]
  · linarith only [hc, h4]
  · linarith only [hd, hq]

theorem absent_of_sine_constant {c : TransportPairs} {j m : ℕ} {n : ℝ}
    (h : c.OscillatesOn n J j m) (ho : IsOpen J) (hn : n ≠ 0) (hm : 0 < m)
    (hc : ∀ x ∈ J, ∀ y ∈ J, c.b j m x = c.b j m y) : c.AbsentOn J j m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have ha (l : ℝ) (hl : l ∈ J) : c.a j m l = 0 := by
    have hb := deriv_of_eqOn (c := c.b j m l) ho (fun x hx => hc x hx l hl) hl
    rw [(h.2.2 l hl).2] at hb
    exact (mul_eq_zero.mp hb).resolve_left (mul_ne_zero hm' hn)
  intro l hl
  refine ⟨ha l hl, ?_⟩
  have hd := deriv_of_eqOn ho ha hl
  rw [(h.2.2 l hl).1] at hd
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero (neg_ne_zero.mpr hm') hn)

theorem absent_of_constant (h : d.RegularOn J) (hp : d.ParticularThrough J 3)
    (hf : Forcing d J) (hc : d.ConstantOn J) :
    d.modes.AbsentOn J 4 2 ∧ d.modes.AbsentOn J 4 4 := by
  have hC := C_constant (d := d.without 4) h.isOpen hc (particular_without hp) 5
  have h4 : d.modes.AbsentOn J 4 4 := by
    apply absent_of_sine_constant (h.modes 4 4 (by decide) (by unfold TransportPairs.slot; decide)) h.isOpen h.transverse
      (by decide)
    intro x hx y hy
    have he := hC 2 hx hy
    rw [hf.c52 x hx, hf.c52 y hy] at he
    linarith only [he]
  refine ⟨?_, h4⟩
  apply absent_of_sine_constant (h.modes 4 2 (by decide) (by unfold TransportPairs.slot; decide)) h.isOpen h.transverse
    (by decide)
  intro x hx y hy
  have he := hC 4 hx hy
  rw [hf.c54 x hx, hf.c54 y hy, (h4 x hx).2, (h4 y hy).2] at he
  linarith only [he]

end QS.Quartic
