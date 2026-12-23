module

public import QS.Proofs.AlgFastBranchSeries
public import QS.Proofs.AlgFastBranchCurve

/-! A subalgebra witnessing nondivisibility. All its coefficients
lift back to the completed component after restoring their weights.
This criterion also applies if the two relevant slots have log terms. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Fixed.Grading

open HahnSeries LaurentSeries

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]
  {p : Fixed A} (g : Grading p K)

def ring : Subalgebra ℂ (LaurentSeries g.F) where
  carrier := {x | ∀ i : ℤ, g.b.field.val (x.coeff i) * g.b.σ g.b.z ^ i ∈ g.b.σ.range}
  zero_mem' := fun i => by rw [coeff_zero,map_zero,zero_mul]; exact zero_mem _
  one_mem' := fun i => by
    rw [← single_zero_one,coeff_single]
    split
    · subst i
      rw [map_one,zpow_zero,one_mul]
      exact one_mem _
    · rw [map_zero,zero_mul]; exact zero_mem _
  algebraMap_mem' := fun c i => by
    rw [constant_map, coeff_single]
    split
    · subst i
      rw [g.b.field.val.commutes,zpow_zero,mul_one]
      exact g.b.σ.range.algebraMap_mem _
    · rw [map_zero,zero_mul]; exact zero_mem _
  add_mem' := fun hx hy i => by
    rw [HahnSeries.coeff_add, map_add, add_mul]
    exact add_mem (hx i) (hy i)
  mul_mem' := fun hx hy i => by
    rw [HahnSeries.coeff_mul,map_sum,Finset.sum_mul]
    apply sum_mem
    intro q hq
    rw [Finset.mem_antidiagonal] at hq
    rw [map_mul, ← hq.2.2,zpow_add₀ g.b.regular,mul_mul_mul_comm]
    exact mul_mem (hx _) (hy _)

theorem mon_mem (i : ℕ) (x : g.F) (hx : (x : K)*g.b.σ g.b.z^i ∈ g.b.σ.range) :
    single (i:ℤ) x ∈ g.ring := by
  intro j
  rw [coeff_single]
  split
  · subst j; rw [zpow_natCast]; exact hx
  · rw [map_zero,zero_mul]; exact zero_mem _

theorem not_divisible {Q : Ideal p.Ring} (hQ : RingHom.ker g.b.σ ≤ Q) (hz : g.b.z ∈ Q)
    (U : A) (q : ℕ) (hu : p.piece q U ∉ Q) :
    ¬∃ f ∈ g.ring, single (q:ℤ) ((g.series U).coeff q) = single 1 1 * f := by
  rintro ⟨f,hf,he⟩
  have hx := congrArg (fun a : LaurentSeries g.F => a.coeff q) he
  change (single (q:ℤ) ((g.series U).coeff q)).coeff q =
    (single (1:ℤ) 1 * f).coeff q at hx
  rw [coeff_single_same, coeff_single_mul, one_mul, slot] at hx
  obtain ⟨y,hy⟩ := hf (q-1)
  change g.b.σ y = (f.coeff ((q:ℤ)-1) : K) * g.b.σ g.b.z ^ ((q:ℤ)-1) at hy
  have hmem : p.piece q U - g.b.z*y ∈ RingHom.ker g.b.σ := by
    rw [RingHom.mem_ker,map_sub,map_mul,hy,sub_eq_zero,g.coeff_scaled,hx,
      ← zpow_natCast]
    rw [mul_left_comm,← zpow_one_add₀ g.b.regular]
    simp
  exact hu (by simpa using Q.add_mem (hQ hmem) (Q.mul_mem_right y hz))

theorem angular {Q : Ideal p.Ring} (hQ : RingHom.ker g.b.σ ≤ Q) (hz : g.b.z ∈ Q)
    (U V : A) (q : ℕ) (hq : q = 1 ∨ q = 3) (hu : p.piece q U ∉ Q) :
    Angular g.ring ((g.series U).coeff 1) ((g.series V).coeff 2) ((g.series U).coeff 3) := by
  constructor
  · apply g.mon_mem 1
    change (1 : K) * g.b.σ g.b.z^1 ∈ _
    rw [one_mul,pow_one]
    exact ⟨_,rfl⟩
  · apply g.mon_mem 2
    refine ⟨p.piece 2 V,?_⟩
    change g.b.σ (p.piece 2 V) = ((g.series V).coeff ((2:ℕ) : ℤ) : K) * g.b.σ g.b.z ^ 2
    rw [g.slot,g.coeff_scaled]
  rintro ⟨ha,hb⟩
  apply g.not_divisible hQ hz U q hu
  rcases hq with rfl|rfl
  · exact ha
  · exact hb

end

end QS.ParticularAlg.Fast.Branch.Fixed.Grading
