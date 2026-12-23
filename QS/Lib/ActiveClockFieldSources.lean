module

public import QS.Lib.ActiveClockFieldDisk

/-! Dependence of the radial source through degree j on exactly the permitted
slots through that degree. Later slots have strictly higher homogeneous degree. -/

public section

namespace QS.ActiveClock

open Pressure LaurentSeries

variable {E : Subalgebra ℂ ℂ⸨X⸩} {s : ℝ}

theorem disk_strength (r : PressureProfiles) : strength r ∈ disk E s ⊤ :=
  add_mem (add_mem (one_mem _) disk_u)
    (sum_mem fun _ _ => sum_mem fun _ _ =>
      mul_mem (mul_mem (disk_scalar _) (pow_mem disk_u _)) (pow_mem disk_v _))

theorem disk_invStrengthSq (r : PressureProfiles) : invStrengthSq r ∈ disk E s ⊤ :=
  disk_through (sum_mem fun _ _ => mul_mem (disk_scalar _)
    (pow_mem (sub_mem (disk_strength r) (one_mem _)) _)) _

theorem disk_angular (r : PressureProfiles) : Pressure.angular r ∈ disk E s ⊤ :=
  add_mem (add_mem (disk_scalar _) (mul_mem (disk_scalar _) disk_q))
    (mul_mem (disk_scalar _) (pow_mem disk_q 2))

theorem disk_speed (r : PressureProfiles) : speed r ∈ disk E s ⊤ :=
  add_mem (add_mem (disk_scalar _) (mul_mem (disk_scalar _) disk_q))
    (mul_mem (disk_scalar _) (pow_mem disk_q 2))

theorem disk_slope (r : PressureProfiles) : pressureSlope r ∈ disk E s ⊤ :=
  add_mem (add_mem (disk_scalar _) (mul_mem (disk_scalar _) disk_q))
    (mul_mem (disk_scalar _) (pow_mem disk_q 2))

theorem disk_mean₂ {p : Poly} (hp : p ∈ disk E s ⊤) : mean₂ p ∈ disk E s ⊤ :=
  mul_mem (disk_scalar _) (disk_axial (add_mem (disk_coeff hp 2 0) (disk_coeff hp 0 2)))

theorem disk_mean₄ {p : Poly} (hp : p ∈ disk E s ⊤) : mean₄ p ∈ disk E s ⊤ :=
  mul_mem (disk_scalar _) (add_mem (add_mem
    (mul_mem (ofNat_mem _ 3) (disk_axial (disk_coeff hp 4 0))) (disk_axial (disk_coeff hp 2 2)))
    (mul_mem (ofNat_mem _ 3) (disk_axial (disk_coeff hp 0 4))))

theorem disk_combined (r : PressureProfiles) : combined r ∈ disk E s ⊤ := by
  have hi := disk_invStrengthSq (E := E) (s := s) r
  have h₂ : 1 - scalar (r.pp / 2) * q ∈ disk E s ⊤ :=
    sub_mem (one_mem _) (mul_mem (disk_scalar _) disk_q)
  have hμ := disk_mean₂ (mul_mem hi h₂)
  have h₄ := add_mem h₂ (mul_mem (mul_mem (disk_scalar (1 / 4))
    (sub_mem (disk_scalar (2 * r.j₂ * r.I₂ - r.pp2))
      (mul_mem (disk_scalar r.pp) hμ))) (pow_mem disk_q 2))
  exact add_mem h₄ (mul_mem (mul_mem (disk_scalar _) (sub_mem
    (sub_mem (disk_scalar _) (mul_mem (disk_scalar _) (disk_mean₄ (mul_mem hi h₄))))
    (mul_mem (disk_scalar _) hμ))) (pow_mem disk_q 3))

theorem disk_longitudinal (r : PressureProfiles) : longitudinal r ∈ disk E s ⊤ :=
  disk_through (sub_mem (disk_combined r)
    (mul_mem (mul_mem (disk_speed r) disk_q) (disk_angular r))) _

theorem disk_density (r : PressureProfiles) : density r ∈ disk E s ⊤ :=
  disk_through (mul_mem (disk_invStrengthSq r) (disk_combined r)) _

theorem disk_angularInverse {p : Poly} (hp : p ∈ disk E s ⊤) :
    angularInverse p ∈ disk E s ⊤ := by
  have h (m : ℕ) := disk_R (disk_part (m := m) hp le_top)
  exact sub_mem (sub_mem (sub_mem (neg_mem (h 1)) (mul_mem (disk_scalar _) (h 2)))
    (mul_mem (disk_scalar _) (add_mem (mul_mem (ofNat_mem _ 10) (h 3))
      (disk_R (disk_R (h 3))))))
    (mul_mem (disk_scalar _) (add_mem (mul_mem (ofNat_mem _ 20) (h 4))
      (disk_R (disk_R (h 4)))))

theorem disk_particular (r : PressureProfiles) : particular r ∈ disk E s ⊤ := by
  have h := disk_density (E := E) (s := s) r
  refine disk_through (mul_mem (sub_mem (disk_scalar _) (mul_mem (disk_scalar _) disk_q))
    (disk_angularInverse (mul_mem (disk_slope r) ?_))) _
  exact sub_mem (sub_mem (sub_mem h (one_mem _)) (mul_mem (disk_mean₂ h) disk_q))
    (mul_mem (disk_mean₄ h) (pow_mem disk_q 2))

theorem disk_harmonic (m : ℕ) :
    (harmonic m).1 ∈ disk E s ⊤ ∧ (harmonic m).2 ∈ disk E s ⊤ := by
  induction m with
  | zero => exact ⟨one_mem _, zero_mem _⟩
  | succ m ih =>
    exact ⟨sub_mem (mul_mem disk_u ih.1) (mul_mem disk_v ih.2),
      add_mem (mul_mem disk_v ih.1) (mul_mem disk_u ih.2)⟩

open MvPolynomial

theorem homogeneous_harmonic (m : ℕ) :
    (harmonic m).1.IsHomogeneous m ∧ (harmonic m).2.IsHomogeneous m := by
  induction m with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ 0⟩
  | succ m ih =>
    have hu : u.IsHomogeneous 1 := isHomogeneous_X _ 0
    have hv : v.IsHomogeneous 1 := isHomogeneous_X _ 1
    have h := (hu.mul ih.1).sub (hv.mul ih.2)
    have h' := (hv.mul ih.1).add (hu.mul ih.2)
    rw [Nat.add_comm] at h h'
    exact ⟨h, h'⟩

private theorem harmonic_term (c : TransportPairs) {j m : ℕ} (hm : TransportPairs.slot j m) :
    IsHomogeneous (q ^ ((j - m) / 2) *
      (axial (c.a j m) * (harmonic m).1 + axial (c.b j m) * (harmonic m).2)) j := by
  have hq : q.IsHomogeneous 2 := (isHomogeneous_X_pow (0 : Fin 2) 2).add
    (isHomogeneous_X_pow 1 2)
  obtain ⟨ha, hb⟩ := homogeneous_harmonic m
  have h := (hq.pow ((j - m) / 2)).mul ((ha.C_mul (c.a j m)).add (hb.C_mul (c.b j m)))
  rwa [show 2 * ((j - m) / 2) + m = j by unfold TransportPairs.slot at hm; omega] at h

/-- Membership of phases only through the requested degree. -/
@[expose] def ThroughModes (d : PressureData) (E : Subalgebra ℂ ℂ⸨X⸩) (s : ℝ) (n : ℕ) : Prop :=
  ∀ j m : ℕ, j ≤ n → j ≤ 4 → TransportPairs.slot j m →
    d.modes.a j m ∈ germs E s ∧ d.modes.b j m ∈ germs E s

theorem disk_radial {d : PressureData} {n : ℕ} (hm : ThroughModes d E s n) :
    Pressure.radial d ∈ disk E s ↑n := by
  unfold Pressure.radial
  refine add_mem (disk_all (disk_particular _)) (sum_mem fun j hj => ?_)
  unfold transported
  refine sum_mem fun m hm' => ?_
  split
  · rename_i he
    have hs : TransportPairs.slot j m := ⟨(Finset.mem_Icc.mp hm').1, (Finset.mem_Icc.mp hm').2, he⟩
    by_cases hn : j ≤ n
    · obtain ⟨ha, hb⟩ := hm _ _ hn (Finset.mem_Icc.mp hj).2 hs
      obtain ⟨hu, hv⟩ := disk_harmonic (E := E) (s := s) m
      exact disk_all (mul_mem (pow_mem disk_q _) (add_mem (mul_mem (disk_axial ha) hu)
        (mul_mem (disk_axial hb) hv)))
    · intro e he
      have hdeg : e.degree ≤ n := WithTop.coe_le_coe.mp he
      rw [(harmonic_term d.modes hs).coeff_eq_zero (by omega)]
      exact zero_mem _
  · exact zero_mem _

end QS.ActiveClock
