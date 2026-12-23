module

public import QS.Lib.ParticularAlgDisk

/-! The full pressure source in a differential ring. The top profile
constants are arbitrary. No smoothness of the fourth modes is needed. -/

@[expose] public section

namespace QS.ParticularAlg.Disk

open Pressure PressureInput

noncomputable section

variable {B : Ring}

namespace All

variable (r : PressureProfiles) {f : Poly}

theorem q : All B Pressure.q := (u.pow _).add (v.pow _)

theorem angular : All B (Pressure.angular r) :=
  ((scalar _).add ((scalar _).mul q)).add ((scalar _).mul (q.pow _))

theorem speed : All B (Pressure.speed r) :=
  ((scalar _).add ((scalar _).mul q)).add ((scalar _).mul (q.pow _))

theorem slope : All B (pressureSlope r) :=
  ((scalar _).add ((scalar _).mul q)).add ((scalar _).mul (q.pow _))

theorem mean₂ (h : All B f) : All B (Pressure.mean₂ f) :=
  (scalar _).mul (axial (add_mem (h _) (h _)))

theorem mean₄ (h : All B f) : All B (Pressure.mean₄ f) :=
  (scalar _).mul ((((num 3).mul (axial (h _))).add (axial (h _))).add
    ((num 3).mul (axial (h _))))

theorem strength : All B (Pressure.strength r) :=
  (one.add u).add (sum fun _ _ => sum fun _ _ => ((scalar _).mul (u.pow _)).mul (v.pow _))

theorem inv : All B (invStrengthSq r) :=
  (sum fun _ _ => (scalar _).mul (((strength r).sub one).pow _)).through _

theorem combined : All B (Pressure.combined r) := by
  have h₂ : All B (1 - Pressure.scalar (r.pp / 2) * Pressure.q) :=
    one.sub ((scalar _).mul q)
  have h₄ := h₂.add (((scalar (B := B) (1/4)).mul
    ((scalar (2*r.j₂*r.I₂-r.pp2)).sub ((scalar r.pp).mul (((inv r).mul h₂).mean₂)))).mul
      (q.pow 2))
  exact h₄.add (((scalar _).mul (((scalar _).sub
    ((scalar _).mul (((inv r).mul h₄).mean₄))).sub ((scalar _).mul (((inv r).mul h₂).mean₂)))).mul
      (q.pow _))

theorem density : All B (Pressure.density r) := ((inv r).mul (combined r)).through _

theorem longitudinal : All B (Pressure.longitudinal r) :=
  ((combined r).sub (((speed r).mul q).mul (angular r))).through _

theorem angularInverse (h : All B f) : All B (Pressure.angularInverse f) := by
  have hs (m n : ℕ) [m.AtLeastTwo] : All B
      (ofNat(m) * Pressure.R (degreePart f n) + Pressure.R (Pressure.R (Pressure.R (degreePart f n)))) :=
    ((num m).mul (h.part n).R).add (h.part n).R.R.R
  exact ((((h.part 1).R.neg.sub ((scalar _).mul (h.part 2).R)).sub
    ((scalar _).mul (hs 10 3))).sub ((scalar _).mul (hs 20 4)))

theorem particular : All B (Pressure.particular r) :=
  (((scalar _).sub ((scalar _).mul q)).mul ((slope r).mul
    ((((density r).sub one).sub ((density r).mean₂.mul q)).sub
      ((density r).mean₄.mul (q.pow 2)))).angularInverse).through _

theorem harmonic (m : ℕ) : All B (Pressure.harmonic m).1 ∧ All B (Pressure.harmonic m).2 := by
  induction m with
  | zero => exact ⟨one, zero⟩
  | succ m ih =>
    exact ⟨(u.mul ih.1).sub (v.mul ih.2), (v.mul ih.1).add (u.mul ih.2)⟩

theorem transported {c : TransportPairs} {j : ℕ}
    (h : ∀ m, TransportPairs.slot j m → c.a j m ∈ B.A ∧ c.b j m ∈ B.A) :
    All B (Pressure.transported c j) := by
  apply sum
  intro m hm
  split
  · rename_i he
    obtain ⟨ha,hb⟩ := h m ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2, he⟩
    exact (q.pow _).mul (((axial ha).mul (harmonic m).1).add ((axial hb).mul (harmonic m).2))
  · exact zero

end All

theorem radial_low {d : PressureData} (h : ∀ j m, j ≤ 3 → TransportPairs.slot j m →
    d.modes.a j m ∈ B.A ∧ d.modes.b j m ∈ B.A) : Below B 4 (radial d) := by
  apply Below.add (Below.full (All.particular _))
  generalize he : Finset.Icc 1 4 = S
  have hs : ∀ j ∈ S, j ≤ 4 := fun _ hj => (Finset.mem_Icc.mp (he.symm ▸ hj)).2
  clear he
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .full All.zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    refine Below.add ?_ (ih fun i hi => hs i (Finset.mem_insert_of_mem hi))
    have hj₀ := hs j (Finset.mem_insert_self _ _)
    rcases lt_or_eq_of_le hj₀ with h₁ | rfl
    · exact .full (All.transported (fun m => h _ m (by omega)))
    · exact .high (lowZero_transported _ _)

end

end QS.ParticularAlg.Disk
