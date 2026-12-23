module

public import QS.Lib.ActiveClockFieldTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Signed modes over the arclength clock at a real center. -/

public section

namespace QS.ActiveClock

open Pressure TaylorField LaurentSeries IntermediateField Filter Topology

variable {d : PressureData} {J : Set ℝ} {s : ℝ}

private theorem eigen_pow {u : ℂ⸨X⸩} {μ : ℂ}
    (h : derivative ℂ u = HahnSeries.C μ * u) (n : ℕ) :
    derivative ℂ (u ^ n) = HahnSeries.C (n * μ) * u ^ n := by
  cases n with
  | zero => rw [pow_zero, derivative_one, Nat.cast_zero, zero_mul, map_zero, zero_mul]
  | succ n =>
    rw [derivative_pow, h, pow_succ]
    rw [map_mul, map_natCast, Nat.cast_succ]
    ring

private theorem eigen_zpow {u : ℂ⸨X⸩} {μ : ℂ}
    (h : derivative ℂ u = HahnSeries.C μ * u) (hu : u ≠ 0) (z : ℤ) :
    derivative ℂ (u ^ z) = HahnSeries.C (z * μ) * u ^ z := by
  obtain ⟨n, rfl | rfl⟩ := z.eq_nat_or_neg
  · rw [zpow_natCast, Int.cast_natCast, eigen_pow h]
  · rw [zpow_neg, zpow_natCast, derivative_inv (pow_ne_zero n hu), eigen_pow h,
      Int.cast_neg, Int.cast_natCast, neg_mul (n : ℂ), map_neg]
    field_simp

/-- Compare two eigenvectors with the same eigenvalue by differentiating
their quotient. The first vector may vanish. -/
theorem eigen_multiple {u v rate : ℂ⸨X⸩} (hu : u ≠ 0)
    (du : derivative ℂ u = rate * u) (dv : derivative ℂ v = rate * v) :
    ∃ a : ℂ, v = HahnSeries.C a * u := by
  have hz : derivative ℂ (v * u⁻¹) = 0 := by
    rw [derivative_mul, derivative_inv hu, du, dv]
    field_simp
    ring
  refine ⟨(v * u⁻¹).coeff 0, ?_⟩
  rw [← (derivative_eq_zero_iff _).mp hz, inv_mul_cancel_right₀ hu]

theorem oscillator_D (hr : d.RegularOn J) (hs : s ∈ J)
    {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    derivative ℂ (taylorAt (d.modes.a j m) s) =
      -HahnSeries.C (m * (d.profiles.n : ℂ)) * taylorAt (d.modes.b j m) s ∧
    derivative ℂ (taylorAt (d.modes.b j m) s) =
      HahnSeries.C (m * (d.profiles.n : ℂ)) * taylorAt (d.modes.a j m) s := by
  have h := (hr.modes j m hj hm).2.2
  have ha : deriv (d.modes.a j m) =ᶠ[𝓝 s]
      fun l => -(m : ℝ) * d.profiles.n * d.modes.b j m l :=
    eventually_of_mem (hr.isOpen.mem_nhds hs) fun l hl => (h l hl).1
  have hb : deriv (d.modes.b j m) =ᶠ[𝓝 s]
      fun l => (m : ℝ) * d.profiles.n * d.modes.a j m l :=
    eventually_of_mem (hr.isOpen.mem_nhds hs) fun l hl => (h l hl).2
  rw [← taylor_deriv, ← taylor_deriv, taylor_congr ha, taylor_congr hb,
    taylor_const_mul, taylor_const_mul]
  simp [neg_mul]

theorem oscillator_eigen (hr : d.RegularOn J) (hs : s ∈ J)
    {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    let v := taylorAt (d.modes.a j m) s + HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s
    derivative ℂ v = HahnSeries.C (Complex.I * (m * (d.profiles.n : ℂ))) * v := by
  obtain ⟨ha, hb⟩ := oscillator_D hr hs hj hm
  have hI : (HahnSeries.C Complex.I : ℂ⸨X⸩) ^ 2 = -1 := by
    rw [← map_pow, Complex.I_sq, map_neg, map_one]
  dsimp only
  rw [map_add, derivative_mul, ha, hb, derivative_C, zero_mul, zero_add, map_mul _ Complex.I]
  ring_nf
  rw [hI]
  ring

theorem mode_frequency {p : ℤ} {h m : ℕ} (hg : 0 < d.profiles.g)
    (hw : IsReducedSpeed (d.profiles.g * d.profiles.n) p h) (hh : h ∣ m) :
    ∃ z : ℤ, (z : ℂ) * (Complex.I * (d.profiles.g⁻¹ : ℝ)) =
      Complex.I * (m * (d.profiles.n : ℂ)) := by
  obtain ⟨q, rfl⟩ := hh
  refine ⟨(q : ℤ) * p, ?_⟩
  have hh' : (h : ℝ) ≠ 0 := by exact_mod_cast hw.2.1.ne'
  have hp := (eq_div_iff hh').mp hw.2.2.2
  have hpc := congrArg Complex.ofReal hp
  push_cast at hpc ⊢
  rw [← hpc]
  have hg' : (d.profiles.g : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  field_simp

theorem signed_modes (hr : d.RegularOn J) (hs : s ∈ J)
    {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m)
    {p : ℤ} {h : ℕ} (hg : 0 < d.profiles.g)
    (hw : IsReducedSpeed (d.profiles.g * d.profiles.n) p h) (hh : h ∣ m) :
    ∃ (z : ℤ) (a : ℂ),
      taylorAt (d.modes.a j m) s + HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C a * d.clockAt s ^ z ∧
      taylorAt (d.modes.a j m) s - HahnSeries.C Complex.I * taylorAt (d.modes.b j m) s =
        HahnSeries.C (starRingEnd ℂ a) * d.clockAt s ^ (-z) := by
  obtain ⟨z, hz⟩ := mode_frequency hg hw hh
  have hdz := eigen_zpow (clock_D d s) (clock_ne_zero d s) z
  rw [hz] at hdz
  obtain ⟨a, ha⟩ := eigen_multiple (zpow_ne_zero z (clock_ne_zero d s)) hdz
    (oscillator_eigen hr hs hj hm)
  refine ⟨z, a, ha, ?_⟩
  have hc := congrArg laurentConj ha
  have hclock : laurentConj (d.clockAt s) = (d.clockAt s)⁻¹ := laurentConj_clock _
  have hconj (c : ℂ) : laurentConj (HahnSeries.C c) = HahnSeries.C (starRingEnd ℂ c) := by
    ext i
    simp only [coeff_laurentMap, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs <;> simp
  rw [map_add, map_mul, map_mul, map_zpow₀, hclock, inv_zpow, ← zpow_neg,
    hconj, hconj, Complex.conj_I, map_neg,
    taylor_real, taylor_real, laurentConj_realToLaurent, laurentConj_realToLaurent] at hc
  rw [← hc, taylor_real, taylor_real]
  ring

theorem two_ne : (2 : ℂ⸨X⸩) ≠ 0 := by
  rw [← map_ofNat (HahnSeries.C : ℂ →+* ℂ⸨X⸩) 2]
  exact HahnSeries.C_ne_zero two_ne_zero

theorem phases_mem {E : IntermediateField ℂ ℂ⸨X⸩} {a b : ℂ⸨X⸩}
    (hp : a + HahnSeries.C Complex.I * b ∈ E)
    (hm : a - HahnSeries.C Complex.I * b ∈ E) : a ∈ E ∧ b ∈ E := by
  constructor
  · have ha := E.div_mem (E.add_mem hp hm) (show (2 : ℂ⸨X⸩) ∈ E from ofNat_mem E 2)
    rwa [show a + HahnSeries.C Complex.I * b + (a - HahnSeries.C Complex.I * b) = a * 2
      by ring, mul_div_cancel_right₀ _ two_ne] at ha
  · have hb := E.div_mem (E.sub_mem hp hm)
      (E.mul_mem (show (2 : ℂ⸨X⸩) ∈ E from ofNat_mem E 2) (C_mem E Complex.I))
    rwa [show a + HahnSeries.C Complex.I * b - (a - HahnSeries.C Complex.I * b) =
      b * (2 * HahnSeries.C Complex.I) by ring,
      mul_div_cancel_right₀ _ (mul_ne_zero two_ne (HahnSeries.C_ne_zero Complex.I_ne_zero))] at hb

theorem absent_at (hr : d.RegularOn J) (hs : s ∈ J) {f : ℝ → ℝ} (hf : ∀ l ∈ J, f l = 0) :
    taylorAt f s = 0 := by
  have he : f =ᶠ[𝓝 s] fun _ => 0 := eventually_of_mem (hr.isOpen.mem_nhds hs) hf
  rw [taylor_congr he, taylor_const, Complex.ofReal_zero, map_zero]

/-- Both phases are already rational functions of the clock. This includes
the particular branch where every pair vanishes and no period is given. -/
theorem modes_mem (hr : d.RegularOn J) (hc : d.CompatibleOn J) (hs : s ∈ J)
    {j m : ℕ} (hj : j ≤ 4) (hm : TransportPairs.slot j m) :
    taylorAt (d.modes.a j m) s ∈ d.clockField s ∧
    taylorAt (d.modes.b j m) s ∈ d.clockField s := by
  by_cases h0 : d.modes.AbsentOn J j m
  · rw [absent_at hr hs (f := d.modes.a j m) (fun l hl => (h0 l hl).1),
        absent_at hr hs (f := d.modes.b j m) (fun l hl => (h0 l hl).2)]
    exact ⟨zero_mem _, zero_mem _⟩
  obtain ⟨hg, _, h | ⟨_, _, p, h, hw, hdiv⟩⟩ := hc
  · exact (h0 (h j m hj hm)).elim
  have hh : h ∣ m := by_contra fun hn => h0 (hdiv j m hj hm hn)
  obtain ⟨z, a, hp, hn⟩ := signed_modes hr hs hj hm hg hw hh
  apply phases_mem
  · rw [hp]
    exact mul_mem (C_mem _ _) (zpow_mem (clock_mem d s) _)
  · rw [hn]
    exact mul_mem (C_mem _ _) (zpow_mem (clock_mem d s) _)

end QS.ActiveClock
