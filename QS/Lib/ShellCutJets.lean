module

public import QS.Lib.IndependentClockDimensionLie
import QS.Lib.PressureRowModel
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Tactic.Ring

/-! Integer jets for the section of the principal shell.

Use six consecutive slots x,u,v,a,s,b. In the free polynomial ring
the derivation on these six variables realizes `Lie.next`. Apply the
substitution b = x + v only to the **result** of the iteration.
The polynomial operations below use the checked evaluator of
`ActiveClockFieldPacked`, including its carry and support checks. -/

@[expose] public section

namespace QS.IndependentClock.Shell.CutTest

open ActiveClock Pole.Formula Term MvPolynomial

noncomputable section

def slot : ℕ → ℕ
  | 4 => 0
  | 5 => 1
  | 12 => 2
  | 40 => 3
  | 42 => 4
  | 41 => 5
  | _ => 6

def source : ℕ → ℕ
  | 0 => 4
  | 1 => 5
  | 2 => 12
  | 3 => 40
  | 4 => 42
  | 5 => 41
  | _ => 0

def encode : Term → Packed
  | c n => Packed.const n
  | v i => Packed.v (slot i)
  | plus f g => Packed.plus (encode f) (encode g)
  | times f g => Packed.times (encode f) (encode g)
  | Term.sq f => Packed.sq (encode f)

theorem encode_gives {R : Type*} [CommRing R] (y : ℕ → R) (f : Term) :
    Packed.Gives y (encode f) (value (y ∘ slot) f) := by
  induction f with
  | c n => exact Packed.num y n
  | v i => exact Packed.var y (slot i)
  | plus _ _ h₁ h₂ => exact h₁.add h₂
  | times _ _ h₁ h₂ => exact h₁.mul h₂
  | sq _ h => exact h.square

def rates : List (ℕ × Packed) :=
  (List.range 6).map fun i => (i, encode (Lie.field (source i)))

def full : ℕ → Packed
  | 0 => encode quartic
  | n+1 => (full n).diff rates []

def sectionJet (n : ℕ) :=
  (full n).subst 5 ((Packed.v 0).plus (Packed.v 2))

private abbrev Free := MvPolynomial ℕ ℤ

private def flow : Derivation ℤ Free Free :=
  mkDerivation ℤ fun i => value (X ∘ slot) (Lie.field (source i))

private theorem flow_slot (i : ℕ) :
    flow (X (slot i)) = value (X ∘ slot) (Lie.field i) := by
  unfold flow
  rw [mkDerivation_X]
  unfold slot
  split <;> try rfl
  rw [show Lie.field i = c 0 by unfold Lie.field; split <;> first | rfl | contradiction]
  rfl

private theorem flow_next (f : Term) :
    flow (value (X ∘ slot) f) = value (X ∘ slot) (Lie.next f) := by
  induction f with
  | c z => simp [value, Lie.next, Derivation.map_intCast]
  | v i => exact flow_slot i
  | plus f g hf hg => rw [value, map_add, hf, hg, Lie.next, value]
  | times f g hf hg =>
    simp only [value, Lie.next, Derivation.leibniz, smul_eq_mul, hf, hg]
    ring
  | sq f hf =>
    simp only [value, Lie.next, mul, _root_.sq, Derivation.leibniz, smul_eq_mul, hf,
      Int.cast_ofNat]
    ring

private theorem full_gives (n : ℕ) :
    Packed.Gives X (full n) (value (X ∘ slot) (Lie.jet n) : Free) := by
  induction n with
  | zero => exact encode_gives X quartic
  | succ n ih =>
    rw [Lie.jet, Function.iterate_succ_apply', ← flow_next]
    have h := Packed.diff_val (x := X) (cs := rates) (fixed := []) (full n) flow ?_ (by simp)
    · intro ok
      rw [full, h ok, ih (by simp only [full, Packed.diff, Bool.and_eq_true] at ok; exact ok.1.1.1)]
      rfl
    · intro w hw
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
      change Packed.Gives X _ (flow (X i))
      rw [flow, mkDerivation_X]
      exact encode_gives X _

/-- The specialization can even be in positive characteristic.
No derivative is taken on the five-variable section. -/
theorem sectionJet_gives {R : Type*} [CommRing R] (y : ℕ → R)
    (hb : y 5 = y 0 + y 2) (n : ℕ) :
    Packed.Gives y (sectionJet n) (value (y ∘ slot) (Lie.jet n)) := by
  intro ok
  have h : Packed.Gives y ((Packed.v 0).plus (Packed.v 2)) (y 5) := by
    rw [hb]
    exact (Packed.var y 0).add (Packed.var y 2)
  refine (Packed.subst_val (full n) h ok).trans ?_
  have hf := full_gives n (by
    simp only [sectionJet, Packed.subst, Bool.and_eq_true] at ok
    exact ok.1.1)
  have he := congrArg (eval₂Hom (Int.castRingHom R) y) hf
  unfold Packed.val at he ⊢
  rw [PressureRowModel.map_eval, Lie.map] at he
  simpa only [Function.comp_def, eval₂Hom_X'] using he

end
end QS.IndependentClock.Shell.CutTest
