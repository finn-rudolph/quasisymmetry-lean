module

public import QS.Lib.IndependentClockExclusionRates
public import QS.Lib.MomentFieldPlace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A clock endpoint over the full field of constants. Use the
negative derivative above the pole of the inverse clock. Every
unit has strictly positive derivative order. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock ActiveClock.LogOrder MomentField MomentField.Puiseux IntermediateField

noncomputable section

variable {K : Type*} [Field K] [CharZero K] {D : K → K} {t : K}

structure ClockOrder (D : K → K) (t : K) (o : K → ℚ) : Prop where
  order : IsOrder o
  time : o t = 1
  base : ∀ a : K, D a = 0 → a ≠ 0 → o a = 0
  action : ∀ a : K, a ≠ 0 → Higher o (D a - (o a:K)*a) (o a)

variable [Algebra ℝ K]

def invariants (D : K → K) := adjoin ℝ {x | D x = 0}

omit [CharZero K] in
theorem inv_mem_iff (h : IsRealDeriv D) (a : K) : a ∈ invariants D ↔ D a = 0 :=
  ⟨fun hx => h.eq_zero_of_mem_adjoin (S := {x | D x = 0}) (fun _ hx => hx) hx,
    fun hx => subset_adjoin _ _ (show a ∈ {x | D x = 0} from hx)⟩

theorem ClockOrder.exists_of (h : IsRealDeriv D) (ht : t ≠ 0) (hd : D t = t)
    (ha : ∀ x : K, IsAlgebraic (Extension (invariants D) t⁻¹) x) :
    ∃ o, ClockOrder D t o := by
  let d := fun x => -D x
  have hm : IsDerivative d := ⟨fun a b => by simp [d,h.add,add_comm],
    fun a b => by rw [show d (a*b) = -(D a*b+a*D b) from congrArg Neg.neg (h.mul a b)]
                  unfold d; ring⟩
  have h₀ : ∀ x ∈ invariants D, d x = 0 := fun x hx => by
    rw [show d x = -D x from rfl,(inv_mem_iff h x).mp hx,neg_zero]
  have hr (x : ℝ) : d (algebraMap ℝ K x) = 0 := h₀ _ ((invariants D).algebraMap_mem _)
  have hk : IsDerivOn (invariants D) d :=
    ⟨fun a ha => (h₀ a ha).symm ▸ zero_mem _,fun a _ b _ => hm.add a b,
      fun a _ b _ => hm.mul a b,hr⟩
  have he : IsDerivOn (⊤ : IntermediateField ℝ K) d :=
    ⟨fun _ _ => by trivial,fun a _ b _ => hm.add a b,fun a _ b _ => hm.mul a b,hr⟩
  have hi : IsDerivInto (⊤ : IntermediateField ℝ K) d := ⟨he.add,he.mul,he.const⟩
  have ht' : d t⁻¹ = t⁻¹ := by
    unfold d
    rw [h.inv ht,hd]
    field_simp
  have hh : Transcendental (invariants D) t⁻¹ := fun hb => inv_ne_zero ht
    (ht'.symm.trans (hi.eq_zero_of_isAlgebraic le_top h₀ (by trivial) hb))
  obtain ⟨o,ho,hk',hp⟩ := exists_order_pole hh
  have p : AtInfinity (invariants D) t⁻¹ o := ⟨ho,hk',hp,inv_ne_zero ht⟩
  have hu : Euler (invariants D) ⊤ o d := by
    refine ⟨le_top,he,h₀,fun a _ _ => ?_⟩
    have hv : OrdGe o (d t⁻¹ / t⁻¹) 0 := by
      rw [ht',div_self (inv_ne_zero ht)]
      exact .of_eq ho.one
    simpa using loss p hm (fixed hk) (ha a) (OrdGe.of_eq (a := a) rfl)
      le_rfl (.zero _) hv
  refine ⟨o,ho,?_,fun a he => hk' a ((inv_mem_iff h _).mpr he),fun a hn => ?_⟩
  · rw [ho.inv ht] at hp
    exact neg_injective hp
  have hv := p.euler_exact hu (by trivial) ht' (by trivial) (ha a) hn
  convert hv.neg ho using 1
  unfold d
  ring

end
end QS.ClockExclusion
