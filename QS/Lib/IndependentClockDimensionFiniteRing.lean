module

public import QS.Lib.IndependentClockDimensionAtOne
public import Mathlib.RingTheory.Adjoin.FG
import QS.Lib.HorizonVelocityCoordinates
import QS.Lib.HorizonVelocityNormal

/-! Construct the Noetherian ring needed for transverse restriction
from finitely many bounded generators. Only derivatives of the listed
generators and the normal functions have to be checked. -/

public section

namespace QS.IndependentClock.Horizon

variable {K : Type*} [Field K] {D : Derivation ℤ K K} {x : ℕ → K}
  {V : ValuationSubring K} {r : K} {R : Subring K}

private def constants (D : Derivation ℤ K K) : Subfield K where
  carrier := {a | D a = 0}
  one_mem' := Derivation.map_one_eq_zero D
  zero_mem' := map_zero D
  mul_mem' {a b} ha hb := by
    change D (a*b) = 0
    rw [Derivation.leibniz,show D a = 0 from ha,show D b = 0 from hb,
      smul_zero,smul_zero,add_zero]
  add_mem' {a b} ha hb := by
    change D (a+b) = 0
    rw [map_add,show D a = 0 from ha,show D b = 0 from hb,add_zero]
  neg_mem' {a} ha := by
    change D (-a) = 0
    rw [map_neg,show D a = 0 from ha,neg_zero]
  inv_mem' {a} ha := by
    change D a⁻¹ = 0
    rw [Derivation.leibniz_inv,show D a = 0 from ha,smul_zero]

private theorem finite_ring (p : Locus D x V) (l : List K)
    (hb : ∀ z ∈ l, z ∈ V) :
    ∃ (R : Subring K) (_ : IsNoetherianRing R), R ≤ V.toSubring ∧
      (∀ z, D z = 0 → z ∈ R) ∧ (∀ z ∈ l, z ∈ R) ∧
      ((∀ z ∈ l, c x*D z ∈ R) → ∀ z ∈ R, c x*D z ∈ R) := by
  classical
  let F := constants D
  let L : Set K := {z | z ∈ l}
  let S := Algebra.adjoin F L
  have hf : S.FG := Subalgebra.fg_def.mpr ⟨L,List.finite_toSet l,rfl⟩
  let R := S.toSubring
  refine ⟨R,isNoetherianRing_of_fg hf,?_,fun z hz => S.algebraMap_mem ⟨z,hz⟩,
    fun z hz => Algebra.subset_adjoin hz,?_⟩
  · intro a ha
    change a ∈ Algebra.adjoin F L at ha
    induction ha using Algebra.adjoin_induction with
    | mem z hz => exact hb z hz
    | algebraMap z => exact p.constants _ z.property
    | add _ _ _ _ h₁ h₂ => exact V.toSubring.add_mem h₁ h₂
    | mul _ _ _ _ h₁ h₂ => exact V.toSubring.mul_mem h₁ h₂
  intro h z hz
  change z ∈ Algebra.adjoin F L at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz => exact h z hz
  | algebraMap z =>
    change c x*D z.val ∈ R
    rw [show D z.val = 0 from z.property,mul_zero];exact R.zero_mem
  | add a b _ _ ha hb => rw [map_add,mul_add];exact R.add_mem ha hb
  | mul a b ha hb ha' hb' =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,mul_left_comm _ a,mul_left_comm _ b]
    exact R.add_mem (R.mul_mem ha hb') (R.mul_mem hb ha')

private theorem stable_of_gens (δ : Derivation ℤ R R) (l : List K)
    (h : ∀ z ∈ l, ∃ a : R, a ∈ ideal R l ∧ a.val = c x*D z)
    (hd : ∀ z : R, (δ z).val = c x*D z.val) :
    Section.Stable δ (ideal R l) := by
  let I := ideal R l
  let J : Ideal R := {
    carrier := {x | x ∈ I ∧ δ x ∈ I}
    zero_mem' := ⟨I.zero_mem,by rw [map_zero];exact I.zero_mem⟩
    add_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      exact ⟨I.add_mem ha hb,by rw [map_add];exact I.add_mem ha' hb'⟩
    smul_mem' := by
      rintro a b ⟨hb,hb'⟩
      change a*b ∈ I ∧ δ (a*b) ∈ I
      rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
      exact ⟨I.mul_mem_left _ hb,I.add_mem (I.mul_mem_left _ hb') (I.mul_mem_right _ hb)⟩ }
  have hh : I ≤ J := by
    apply Ideal.span_le.mpr
    intro z hz
    obtain ⟨a,ha,ha'⟩ := h z.val hz
    exact ⟨Ideal.subset_span hz,show δ z ∈ I by
      rw [show δ z = a from Subtype.ext ((hd z).trans ha'.symm)];exact ha⟩
  intro z hz
  exact (hh hz).2

variable [CharZero K]

/-- Finite velocity tests on the tilt chart. In any subring containing the constants and the
compact coordinates, their cD velocities are regular. The seven listed normals have velocities
in the ideal they generate. This is the polar substitution of L and B, with the guard
eliminated in the tilt chart. -/
theorem h1_velocities (z : ActiveClock.Polar.Orbit x D) (hx : x 4 ≠ 0)
    (hu : u x ≠ 0) (ha : 1+4*u x ≠ 0)
    (hc : ∀ a, D a = 0 → a ∈ R) (hm : ∀ a ∈ compactCoords x, a ∈ R) :
    (∀ a ∈ compactCoords x, c x*D a ∈ R) ∧ c x*D (c x*D (u x)) ∈ R ∧
    (∀ a ∈ w x :: normals x, ∃ b : R, b ∈ normal R x ∧ b.val = c x*D a) := by
  -- The polynomial tangency identities only clear u.
  have _ := ha
  have h : Velocity.Chart D x R := ⟨z,hx,hc,hm⟩
  exact ⟨h.velocities,h.second_u,h.normal_velocities hu⟩

theorem h1_chart (p : Locus D x V) (l : Direction V x r) :
    ∃ (R : Subring K) (_ : IsNoetherianRing R) (δ : Derivation ℤ R R) (t : R),
      Patch D x V R δ t := by
  let q := (c x*D (u x))⁻¹
  let L := q :: compactCoords x
  obtain ⟨hn,hq⟩ := transverse p l
  have hb : ∀ z ∈ L, z ∈ V := fun z hz => (List.mem_cons.mp hz).elim
    (fun he => he.symm ▸ hq) (coordinates p l z)
  obtain ⟨R,hR,hr,hf,hm,hd⟩ := finite_ring p L hb
  have hs : ∀ z ∈ compactCoords x, z ∈ R :=
    fun z hz => hm z (List.mem_cons_of_mem q hz)
  obtain ⟨_,hu₁,_,hu₂,_⟩ := one_units p
  obtain ⟨hv,hu',hw⟩ := h1_velocities p.orbit p.tilt hu₁ hu₂ hf hs
  have hq' : q ∈ R := hm q List.mem_cons_self
  have hu : u x ∈ R := hs _ (by simp [compactCoords])
  have he : ∀ a ∈ R, c x*D a ∈ R := by
    apply hd
    intro z hz
    rcases List.mem_cons.mp hz with hz|hz
    · rw [hz]
      unfold q
      rw [Derivation.leibniz_inv,smul_eq_mul,mul_left_comm]
      apply R.mul_mem (R.neg_mem (pow_mem hq' 2))
      exact hu'
    exact hv z hz
  let Δ := c x • D
  let f : R →+ R := ⟨⟨fun a => ⟨Δ a.val,he _ a.property⟩,Subtype.ext (map_zero Δ)⟩,
      fun a b => Subtype.ext (map_add Δ a.val b.val)⟩
  let δ := Derivation.mk' f.toIntLinearMap fun a b => Subtype.ext (Derivation.leibniz Δ a.val b.val)
  let t : R := ⟨u x-1,R.sub_mem hu R.one_mem⟩
  have ht : (δ t).val = c x*D (u x) := by
    change c x*D (u x-1) = _
    rw [map_sub,Derivation.map_one_eq_zero,sub_zero]
  refine ⟨R,hR,δ,t,hr,hf,hs,fun _ => rfl,?_,stable_of_gens δ _ hw (fun _ => rfl),rfl,?_⟩
  · intro n hn'
    have hn'' : (↑n:K)⁻¹ ∈ R := hf _ (by
      rw [Derivation.leibniz_inv,D.map_natCast,smul_zero])
    exact isUnit_iff_exists_inv.mpr ⟨⟨_,hn''⟩,Subtype.ext (by
      rw [Subring.coe_mul,show ((n:R):K) = (n:K) from map_natCast R.subtype n,Subring.coe_one]
      exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn'))⟩
  exact isUnit_iff_exists_inv.mpr ⟨⟨q,hq'⟩,Subtype.ext (by
    rw [Subring.coe_mul,ht,Subring.coe_one];exact mul_inv_cancel₀ hn)⟩

end QS.IndependentClock.Horizon
