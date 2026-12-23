module

public import QS.Proofs.TransverseAlgCubic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Dimension at a generic norm pole. Only the dominance of p is needed to bound the whole orbit
field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F]

namespace Fast

open QS.MomentField.Puiseux QS.RankMixed.MixedArc

variable {z : Jet F} {J : F}

/-- Normalized direction (P). All six coordinates use the same sign. -/
def Direction (z : Jet F) (J : F) (o : F → ℚ) : Prop :=
  let β := (z.p*z.D z.T - z.T*z.D z.p)/z.G
  let vanishes := fun y => y = 0 ∨ 0 < o y
  z.p ≠ 0 ∧ vanishes z.p⁻¹ ∧ vanishes (z.X/z.p) ∧
    vanishes (z.D z.G/(2*z.G*z.p)) ∧
    ∃ j, (j = J ∨ j = -J) ∧ vanishes (z.T/z.p+j) ∧
      vanishes (β/z.p-2*j) ∧ vanishes (z.D β/z.p^2+4*j)

/-- The bounded coordinates can have arbitrary residues. -/
def Limits (z : Jet F) (o : F → ℚ) : Prop :=
  let bounded := fun y => y = 0 ∨ 0 ≤ o y
  z.p ≠ 0 ∧ bounded z.p⁻¹ ∧ bounded (z.X/z.p) ∧
    bounded (z.D z.G/(2*z.G*z.p))

def AtInfinity (z : Jet F) (J : F) : Prop :=
  ∀ o : F → ℚ, IsOrder o → (∀ a ∈ z.base J, a ≠ 0 → o a = 0) → o z.G = -1 →
    Limits z o

/-- The orders are on the ambient field, without a differentiation rule. -/
def Principal (z : Jet F) (J : F) : Prop :=
  ∀ o : F → ℚ, IsOrder o → (∀ a ∈ z.base J, a ≠ 0 → o a = 0) → o z.G = -1 →
    Direction z J o

/-- A function vanishing at every pole over the generic base cannot be
a third independent coordinate. Otherwise keep that function a unit. -/
theorem exchange {y : F} (hg : Transcendental (z.base J) z.G)
    (hy : ∀ o : F → ℚ, IsOrder o → (∀ a ∈ z.base J, a ≠ 0 → o a = 0) →
      o z.G = -1 → y = 0 ∨ 0 < o y) :
    y ∈ closure (pairBase J z.K z.G) := by
  by_contra hn
  have nz : y ≠ 0 := fun e => hn (e.symm ▸ zero_mem _)
  have h : z.G ∉ acl (unitBase J z.K : Set F) := by
    rw [mem_acl,IntermediateField.adjoin_self,Tilt.base_eq]
    exact hg
  have ht : Transcendental (pairBase J z.K y) z.G := by
    intro e
    have r : y ∈ acl (insert z.G (unitBase J z.K : Set F)) :=
      acl_exchange ((mem_acl _ _).mpr e) h
    exact hn (in_closure.mpr ((mem_acl _ _).mp r))
  obtain ⟨o,ho,u,pole⟩ := exists_order_pole ht
  have sub : z.base J ≤ pairBase J z.K y := by rw [← Tilt.base_eq]; exact unit_sub
  have a := (hy o ho (fun x hx => u x (sub hx)) pole).resolve_left nz
  exact a.ne' (u y (IntermediateField.subset_adjoin ℝ _ (by simp)) nz)

/-- A bounded function at every generic norm pole is algebraic too.
Divide by G to apply the vanishing version of exchange. -/
theorem bounded_exchange {y : F} (hg : Transcendental (z.base J) z.G)
    (hy : ∀ o : F → ℚ, IsOrder o → (∀ a ∈ z.base J, a ≠ 0 → o a = 0) →
      o z.G = -1 → y = 0 ∨ 0 ≤ o y) :
    y ∈ closure (pairBase J z.K z.G) := by
  have h : y/z.G ∈ closure (pairBase J z.K z.G) := by
    apply exchange hg
    intro o ho hu hp
    rcases hy o ho hu hp with e|e
    · exact .inl (by rw [e,zero_div])
    by_cases n : y = 0
    · exact .inl (by rw [n,zero_div])
    right
    rw [ho.div n hg.ne_zero,hp,sub_neg_eq_add]
    exact add_pos_of_nonneg_of_pos e one_pos
  have m : z.G ∈ closure (pairBase J z.K z.G) :=
    le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  simpa only [div_mul_cancel₀ _ hg.ne_zero] using mul_mem h m

/-- Once K, G and their rates lie in the relative algebraic closure,
differentiating introduces no new independent generator. -/
theorem surface (h : Flow z) (hj : J^2 = -1) (hg : Transcendental (z.base J) z.G)
    (q : AtInfinity z J) : z.orbit ≤ closure (pairBase J z.K z.G) := by
  let M := pairBase J z.K z.G
  let L := closure M
  obtain ⟨o,ho,u,t⟩ := exists_order_pole hg
  have pn := (q o ho u t).1
  have k : z.K ∈ L := le_closure M (unit_sub Tilt.memK)
  have g : z.G ∈ L := le_closure M (IntermediateField.subset_adjoin ℝ _ (by simp))
  have p : z.p ∈ L := by
    have a := inv_mem (bounded_exchange hg (y := z.p⁻¹) fun v hv hu r => (q v hv hu r).2.1)
    rwa [inv_inv] at a
  have x : z.X ∈ L := by
    have a := mul_mem (bounded_exchange hg (y := z.X/z.p) fun v hv hu r => (q v hv hu r).2.2.1) p
    rwa [div_mul_cancel₀ _ pn] at a
  have dg : z.D z.G ∈ L := by
    have a := bounded_exchange hg (y := z.D z.G/(2*z.G*z.p)) fun v hv hu r =>
      (q v hv hu r).2.2.2
    have b := mul_mem a (mul_mem (mul_mem (ofNat_mem L 2) g) p)
    rwa [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero two_ne_zero hg.ne_zero) pn)] at b
  have hm : ∀ a ∈ M, z.D a ∈ L := by
    intro a ha
    apply h.der.deriv_mem_of_adjoin_le (le_closure M) _ ha
    intro y hy
    rcases Set.mem_insert_iff.mp hy with rfl|hy
    · exact dg
    apply h.der.deriv_mem_of_adjoin_le (unit_sub.trans (le_closure M)) _ hy
    intro b hb
    rcases Set.mem_insert_iff.mp hb with rfl|hb
    · rw [h.dK]
      exact mul_mem (mul_mem (ofNat_mem L 2) k) (sub_mem p x)
    rw [Set.mem_singleton_iff.mp hb,h.der.deriv_eq_zero_of_sq_eq_neg_one hj]
    exact zero_mem _
  have d : ∀ a ∈ L, z.D a ∈ L := fun _ ha => algebraic_derivatives h.der M hm ha
  have y : z.T ∈ L := by
    apply closure_sq
    rw [show z.T^2 = z.G-z.p^2 from by rw [Jet.G]; ring]
    exact sub_mem g (pow_mem p 2)
  apply IntermediateField.adjoin_le_iff.mpr
  intro a ha
  simp only [Jet.states,Set.mem_insert_iff,Set.mem_singleton_iff] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact k
  · exact x
  · exact p
  · exact y
  · exact d _ p
  · exact d _ y
  exact sub_mem (mul_mem y (d _ (d _ p))) (mul_mem p (d _ (d _ y)))

end Fast

end

end QS.RankTransverse.V
