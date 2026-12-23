module

public import QS.Lib.IndependentClockExclusionRates
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common Euler operator and a uniformizer in the finite extension itself.
The order is fixed beforehand. We use this first at k and then at t⁻¹. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

noncomputable section

variable {K : Type*} [Field K] {o : K → ℚ}

structure Lattice (o : K → ℚ) (z : K) where
  ho : IsOrder o
  e : ℕ
  pos : 0 < e
  π : K
  ne : π ≠ 0
  step : o π = 1/e
  disc : ∀ x, x ≠ 0 → ∃ j : ℤ, o x = j * o π
  unit : ∀ n : ℕ, n ≠ 0 → o n = 0
  scalar : ∀ q : ℚ, OrdGe o (q:K) 0
  D : K → K
  add : ∀ x y, D (x+y) = D x+D y
  mul : ∀ x y, D (x*y) = D x*y+x*D y
  action : ∀ x, x ≠ 0 → Higher o (D x-(e:K)*(o x:K)*x) (o x)
  eig : D z = (e:K)*z
  order : o z = 1
  nz : z ≠ 0

variable [Algebra ℝ K] [CharZero K] {F : IntermediateField ℝ K} {z : K}

theorem generator [FiniteDimensional (Extension F z) K] :
    ∃ h, IsAlgebraic (Extension F z) h ∧ Extension (Extension F z) h = ⊤ := by
  obtain ⟨h,hh⟩ := Field.exists_primitive_element (Extension F z) K
  refine ⟨h,IsAlgebraic.of_finite _ _,?_⟩
  have he := congrArg (restrictScalars ℝ) hh
  rw [restrictScalars_adjoin,Set.union_singleton] at he
  exact he

theorem lattice (p : AtInfinity F z o) [FiniteDimensional (Extension F z) K] :
    ∃ l : Lattice o z⁻¹, ∀ x ∈ F, l.D x = 0 := by
  obtain ⟨h,ha,hh⟩ := generator (F := F) (z := z)
  obtain ⟨π,_,hn,e,he,hs,hl⟩ :=
    exists_uniformizer_core ha p.order p.base p.pole p.ne
  obtain ⟨d,hd,h₀,hz,hb⟩ := p.extend_bound (isDerivOn_zero F) ha F.one_mem
  rw [one_mul] at hz
  rw [hh] at hd hb
  have hu : Euler F ⊤ o d := ⟨le_top,hd,h₀,hb⟩
  have hunit (n : ℕ) (hn : n ≠ 0) : o n = 0 :=
    p.base _ (F.natCast_mem n) (Nat.cast_ne_zero.mpr hn)
  refine ⟨⟨p.order,e,he,π,hn,hs,?_,hunit,?_,fun x => -(e:K)*d x,?_,?_,?_,?_,?_,inv_ne_zero p.ne⟩,
    fun x hx => by dsimp; rw [h₀ x hx,mul_zero]⟩
  · intro x hx
    apply hl _ _ hx
    rw [Extension,Extension,adjoin_insert_adjoin] at hh
    exact adjoin.mono _ _ _ (Set.insert_subset_insert (Set.insert_subset_insert
      (le_algClosure F))) (show x ∈ adjoin ℝ (insert h (insert z (F : Set K))) by rw [hh]; trivial)
  · intro q
    rw [← map_ratCast (algebraMap ℝ K)]
    exact or_iff_not_imp_left.mpr fun hn => (p.base _ (F.algebraMap_mem _) hn).ge
  · intro x y
    rw [hd.add _ (by trivial) _ (by trivial),mul_add]
  · intro x y
    rw [hd.mul _ (by trivial) _ (by trivial)]
    ring
  · intro x hx
    have hu' := p.euler_exact hu (by trivial) hz (by trivial) (IsAlgebraic.of_finite _ _) hx
    have hv := hu'.mul_ge p.order (OrdGe.of_eq (hunit e he.ne'))
    rw [add_zero] at hv
    convert hv.neg p.order using 1
    ring
  · rw [hd.inv (by trivial) p.ne,hz]
    have := p.ne
    field_simp
  · rw [p.order.inv p.ne,p.pole,neg_neg]

end
end QS.ClockExclusion.Expansion
