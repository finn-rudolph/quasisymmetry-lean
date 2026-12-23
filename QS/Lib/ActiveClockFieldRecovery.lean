module

public import QS.Lib.ActiveClockFieldTerminal
public import QS.Lib.ActiveClockFieldFinite
import QS.Lib.TaylorFieldReal
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Recovering the clock from the unforced state

For the first pair we use the constant length of the oscillator and one
projection (the Q₂ increment). For subsequent pairs the C columns suffice.
In particular, on the branch with no early pairs one can use the moving
curvature tilt projection over the field *without* the clock.
-/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries TaylorField Filter Topology
open scoped ContDiff

variable {E : IntermediateField ℂ ℂ⸨X⸩} {s : ℝ} {d : PressureData} {J : Set ℝ} {r n : ℕ}

private theorem resolve_pair {a b p ν : ℂ⸨X⸩}
    (hsq : ∀ z : ℂ⸨X⸩, z ^ 2 ∈ E → z ∈ E)
    (hp : p ∈ E) (hν : ν ∈ E) (hne : p ^ 2 + ν ^ 2 ≠ 0)
    (hn : a ^ 2 + b ^ 2 ∈ E) (hv : p * a + ν * b ∈ E) : a ∈ E ∧ b ∈ E := by
  have h := E.add_mem (pow_mem hp 2) (pow_mem hν 2)
  have hw : p * b - ν * a ∈ E := by
    apply hsq
    rw [show (p * b - ν * a) ^ 2 = (p ^ 2 + ν ^ 2) * (a ^ 2 + b ^ 2) -
      (p * a + ν * b) ^ 2 by ring]
    exact E.sub_mem (E.mul_mem h hn) (pow_mem hv _)
  have ha := E.div_mem (E.sub_mem (E.mul_mem hp hv) (E.mul_mem hν hw)) h
  have hb := E.div_mem (E.add_mem (E.mul_mem hν hv) (E.mul_mem hp hw)) h
  rw [show p * (p * a + ν * b) - ν * (p * b - ν * a) = a * (p ^ 2 + ν ^ 2) by ring,
    mul_div_cancel_right₀ _ hne] at ha
  rw [show ν * (p * a + ν * b) + p * (p * b - ν * a) = b * (p ^ 2 + ν ^ 2) by ring,
    mul_div_cancel_right₀ _ hne] at hb
  exact ⟨ha, hb⟩

theorem linear_pair (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr2 : 2 ≤ r) (a : DiskData d E.toSubalgebra s 0)
    (hsq : ∀ z : ℂ⸨X⸩, z ^ 2 ∈ E → z ∈ E) :
    d.modes.a 1 1 ∈ germs E.toSubalgebra s ∧ d.modes.b 1 1 ∈ germs E.toSubalgebra s := by
  have h0 := (h.2 2 le_rfl (by omega)).1
  have hQ : Q d 2 ∈ germs E.toSubalgebra s :=
    ⟨((disk_top hr hs 1).Q_mem le_rfl).1, by rw [h0]; exact E.zero_mem⟩
  have hδ : deltaQ d 2 ∈ germs E.toSubalgebra s := sub_mem hQ (a.without_next.Q_mem le_rfl)
  have hv : (fun l => d.pD l * d.modes.a 1 1 l + d.profiles.n * d.modes.b 1 1 l)
      ∈ germs E.toSubalgebra s := by
    refine mem_congr (mul_mem (constant_mem (3 / 2)) hδ) ?_
    filter_upwards [hr.isOpen.mem_nhds hs] with l hl
    rw [Pi.mul_apply, hi.linear l hl]
    ring
  have hm : TransportPairs.slot 1 1 := by unfold TransportPairs.slot; decide
  obtain ⟨ha, hb⟩ := smooth_pair hr hs (by decide) hm
  have hp : ContDiffAt ℝ ∞ d.pD s := ((contDiffAt_deriv a.k.1).div a.k.1 a.hk).add
    (contDiffAt_const.mul a.σ.1)
  have hv' := hv.2
  rw [taylor_add (hp.mul ha) (contDiffAt_const.mul hb), taylor_mul hp ha,
    taylor_const_mul] at hv'
  have hlen : taylorAt (d.modes.a 1 1) s ^ 2 + taylorAt (d.modes.b 1 1) s ^ 2 ∈ E := by
    rw [oscillator_norm hr hs (by decide) hm]
    exact C_mem _ _
  have hne : taylorAt d.pD s ^ 2 + HahnSeries.C (d.profiles.n : ℂ) ^ 2 ≠ 0 := by
    rw [← taylor_const _ s, taylor_real, taylor_real]
    exact realToLaurent_sq_add_sq_ne_zero
      (fun he => taylorSeries_ne_zero (f := fun _ => d.profiles.n) (s₀ := s) a.hn he.2)
  have hp' := (shifted_mem (E := E) hr hs a.stable a.k.2 a.σ.2 a.τ.2).2.1
  obtain ⟨hma, hmb⟩ := resolve_pair hsq hp' (C_mem E _) hne hlen hv'
  exact ⟨⟨ha, hma⟩, ⟨hb, hmb⟩⟩

variable {B : Subalgebra ℂ ℂ⸨X⸩}

theorem DiskData.next (a : DiskData d B s n)
    (h : ∀ m, TransportPairs.slot (n + 1) m →
      d.modes.a (n + 1) m ∈ germs B s ∧ d.modes.b (n + 1) m ∈ germs B s) :
    DiskData d B s (n + 1) := by
  refine ⟨a.stable, a.k, a.ki, a.σ, a.τ, a.hk, a.hn, ?_⟩
  intro j m hj hj4 hm
  rcases hj.eq_or_lt with rfl | hlt
  · exact h _ hm
  · exact a.modes _ _ (by omega) hj4 hm

theorem recover_late (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) (h₂ : DiskData d B s 2) :
    DiskData d B s r := by
  by_cases h3 : 3 ≤ r
  · have h₃ := h₂.next fun _ => cubic_pairs hr hs hi h h3 h₂
    by_cases h4 : 4 ≤ r
    · have h₄ := h₃.next fun _ => quartic_pairs hr hs hi h h4 h₃
      rwa [le_antisymm hr4 h4]
    · rwa [show r = 3 by omega]
  · rwa [show r = 2 by omega]

theorem recover_modes (hr : d.RegularOn J) (hs : s ∈ J) (hi : HasIncrementsOn d J)
    (h : TaylorRowsThrough d s r) (hr2 : 2 ≤ r) (hr4 : r ≤ 4) (a : DiskData d E.toSubalgebra s 0)
    (hsq : ∀ z : ℂ⸨X⸩, z ^ 2 ∈ E → z ∈ E) : DiskData d E.toSubalgebra s r := by
  have h₁ : DiskData d E.toSubalgebra s 1 := by
    refine a.next fun m hm => ?_
    obtain rfl : m = 1 := le_antisymm hm.2.1 hm.1
    exact linear_pair hr hs hi h hr2 a hsq
  have h₂ : DiskData d E.toSubalgebra s 2 := by
    refine h₁.next fun m hm => ?_
    obtain rfl : m = 2 := by unfold TransportPairs.slot at hm; omega
    exact quadratic_pair hr hs hi h hr2 h₁
  exact recover_late hr hs hi h hr2 hr4 h₂

theorem clock_of_state (hr : d.RegularOn J) (hc : d.CompatibleOn J)
    (hs : s ∈ J) (hi : HasIncrementsOn d J) (h : TaylorRowsThrough d s r)
    (hr2 : 2 ≤ r) (hr4 : r ≤ 4) (ha : d.ActiveThroughAt s r)
    {A : IntermediateField ℂ ℂ⸨X⸩}
    (hd : ∀ y ∈ algebraicClosure A ℂ⸨X⸩, derivative ℂ y ∈ algebraicClosure A ℂ⸨X⸩)
    (hk : taylorAt d.k s ∈ A) (hu : IsAlgebraic A (taylorAt d.σ s)) :
    IsAlgebraic A (d.clockAt s) := by
  let E := (algebraicClosure A ℂ⸨X⸩).restrictScalars ℂ
  have hk : taylorAt d.k s ∈ E := mem_algebraicClosure_iff.mpr (algebraic_of_mem hk)
  have hm : taylorAt d.σ s ∈ E := mem_algebraicClosure_iff.mpr hu
  have ht := tau_mem hr hs h hk hm (hd _ hm)
  have hn := hr.isOpen.mem_nhds hs
  have a : DiskData d E.toSubalgebra s 0 :=
    ⟨hd, ⟨hr.curvature.contDiffAt hn, hk⟩, E.inv_mem hk, ⟨hr.tilt.contDiffAt hn, hm⟩,
      ⟨hr.torsion.contDiffAt hn, ht⟩, (hr.positive _ hs).ne', hr.transverse,
      fun _ _ hj _ hs => by unfold TransportPairs.slot at hs; omega⟩
  have hsq : ∀ z : ℂ⸨X⸩, z ^ 2 ∈ E → z ∈ E :=
    fun _ hz => mem_algebraicClosure_iff.mpr
      (IsAlgebraic.of_pow (by decide : 0 < 2) (mem_algebraicClosure_iff.mp hz))
  obtain ⟨j, m, hj, hslt, hact⟩ := ha
  obtain ⟨hma, hmb⟩ := (recover_modes hr hs hi h hr2 hr4 a hsq).modes j m hj (hj.trans hr4) hslt
  exact algebraic_descend (A := E) (fun _ h => mem_algebraicClosure_iff.mp h)
    (clock_of_pair_mem hr hc hs (hj.trans hr4) hslt hact hma.2 hmb.2)

end QS.ActiveClock
