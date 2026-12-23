module

public import QS.Proofs.SliceDriftBalance
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Error ideals. The smaller ideal remembers one transverse derivative.
Both ideals are invariant under any number of longitude derivatives. -/

@[expose] public section

namespace QS.SliceDrift

variable {A : Type*} [CommRing A]

def prolong (T : Diff A) (I : Ideal A) : Ideal A where
  carrier := {x | x ∈ I ∧ T x ∈ I}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨I.add_mem hx hy, by rw [map_add]; exact I.add_mem hx' hy'⟩
  smul_mem' := by
    rintro x y ⟨hy,hy'⟩
    rw [smul_eq_mul]
    exact ⟨I.mul_mem_left _ hy, by
      rw [dmul]
      exact I.add_mem (I.mul_mem_left _ hy) (I.mul_mem_left _ hy')⟩

def stablePart (D : Diff A) (I : Ideal A) : Ideal A := ⨅ n : ℕ, (prolong D)^[n] I

theorem stable_le {D : Diff A} {I : Ideal A} : stablePart D I ≤ I :=
  iInf_le (fun n => (prolong D)^[n] I) 0

theorem stable_deriv {D : Diff A} {I : Ideal A} {x : A} (hx : x ∈ stablePart D I) :
    D x ∈ stablePart D I := by
  refine (Submodule.mem_iInf (fun i => (prolong D)^[i] I)).mpr fun n => ?_
  have h : x ∈ prolong D ((prolong D)^[n] I) := by
    simpa only [Function.iterate_succ_apply'] using
      (Submodule.mem_iInf (fun i => (prolong D)^[i] I)).mp hx (n+1)
  exact h.2

theorem stable_step {D : Diff A} {I : Ideal A} {x : A}
    (hx : x ∈ I) (hd : D x ∈ stablePart D I) : x ∈ stablePart D I := by
  refine (Submodule.mem_iInf (fun i => (prolong D)^[i] I)).mpr fun n => ?_
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨ih, (Submodule.mem_iInf (fun i => (prolong D)^[i] I)).mp hd n⟩

theorem stable_const {D : Diff A} {I : Ideal A} {x : A}
    (hx : x ∈ I) (hd : D x = 0) : x ∈ stablePart D I :=
  stable_step hx (hd.symm ▸ zero_mem _)

theorem stable_prolong {D T : Diff A} {I : Ideal A}
    (hc : ∀ a, T (D a) = D (T a)) {x : A} (hx : x ∈ prolong T (stablePart D I)) :
    D x ∈ prolong T (stablePart D I) :=
  ⟨stable_deriv hx.1, by rw [hc]; exact stable_deriv hx.2⟩

/-- An equality of reduced scalars may be differentiated when its error
is sent into the smaller class of acceptable errors at the target. -/
theorem project_deriv {I J : Ideal A} (D : Diff A) (hD : ∀ a ∈ I, D a ∈ J)
    {a b : A} (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) :
    Ideal.Quotient.mk J (D a) = Ideal.Quotient.mk J (D b) := by
  rw [Ideal.Quotient.eq] at h ⊢
  rw [← map_sub]
  exact hD _ h

end QS.SliceDrift
