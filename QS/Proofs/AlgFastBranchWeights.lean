module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Tactic.Ring

/-! Generalized weights of a derivation. We will project in each finite
quotient first. The ambient algebra itself need not be finite dimensional. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

open Module

variable {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
  {D : Derivation ℂ A A} {E : Derivation ℂ B B}
  {x y : A} {a b : ℂ}

def Weight (D : Derivation ℂ A A) (a : ℂ) (x : A) : Prop :=
  x ∈ End.genEigenspace D.toLinearMap a ⊤

def lower (D : Derivation ℂ A A) (a : ℂ) : A →ₗ[ℂ] A :=
  D.toLinearMap - a • 1

theorem lower_apply : lower D a x = D x - a • x := rfl

theorem weight_iff : Weight D a x ↔ ∃ m : ℕ, (lower D a)^[m] x = 0 := by
  simp only [Weight, End.mem_genEigenspace_top, LinearMap.mem_ker, pow_apply_eq_iterate, lower]

theorem Weight.zero (D : Derivation ℂ A A) (a : ℂ) : Weight D a 0 := zero_mem _

theorem Weight.add (hx : Weight D a x) (hy : Weight D a y) : Weight D a (x+y) := add_mem hx hy

theorem Weight.sub (hx : Weight D a x) (hy : Weight D a y) : Weight D a (x-y) := sub_mem hx hy

theorem Weight.smul (hx : Weight D a x) (c : ℂ) : Weight D a (c • x) :=
  Submodule.smul_mem _ _ hx

theorem Weight.of_lower (hx : Weight D a (lower D a x)) : Weight D a x := by
  obtain ⟨m,hm⟩ := weight_iff.mp hx
  exact weight_iff.mpr ⟨m+1, by rw [Function.iterate_succ_apply]; exact hm⟩

theorem Weight.eigen (h : D x = a • x) : Weight D a x := by
  apply Weight.of_lower
  rw [lower_apply, h, sub_self]
  exact .zero _ _

theorem Weight.scalar (D : Derivation ℂ A A) (c : ℂ) : Weight D 0 (algebraMap ℂ A c) :=
  eigen (by rw [D.map_algebraMap, zero_smul])

theorem Weight.map (hx : Weight D a x) (f : A →ₗ[ℂ] B) (hf : ∀ x, E (f x) = f (D x)) :
    Weight E a (f x) :=
  End.mapsTo_genEigenspace_of_comp (f := D.toLinearMap) (g := E.toLinearMap)
    f (LinearMap.ext hf) a ⊤ hx

theorem Weight.diff (hx : Weight D a x) : Weight D a (D x) :=
  hx.map D.toLinearMap fun _ => rfl

theorem Weight.down (hx : Weight D a x) : Weight D a (lower D a x) :=
  hx.diff.sub (hx.smul _)

theorem Weight.mul (hx : Weight D a x) (hy : Weight D b y) : Weight D (a+b) (x*y) := by
  obtain ⟨m,hm⟩ := weight_iff.mp hx
  obtain ⟨n,hn⟩ := weight_iff.mp hy
  clear hx hy
  induction m generalizing x y n with
  | zero =>
    rw [show x = 0 from hm, zero_mul]
    exact .zero _ _
  | succ m ih =>
    induction n generalizing y with
    | zero =>
      rw [show y = 0 from hn, mul_zero]
      exact .zero _ _
    | succ n jh =>
      rw [Function.iterate_succ_apply] at hn
      apply Weight.of_lower
      have hl : lower D (a+b) (x*y) = lower D a x * y + x * lower D b y := by
        rw [lower_apply, lower_apply, lower_apply, D.leibniz, smul_eq_mul, smul_eq_mul,
          sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, add_smul]
        ring
      rw [hl]
      exact (ih (x := lower D a x) (by rwa [← Function.iterate_succ_apply]) (n+1)
        (by rwa [Function.iterate_succ_apply])).add (jh hn)

theorem Weight.pow (hx : Weight D a x) (n : ℕ) : Weight D (n*a) (x^n) := by
  induction n with
  | zero => simp only [pow_zero, Nat.cast_zero, zero_mul]; exact .eigen (by simp)
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact ih.mul hx

section Finite

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]

theorem complements (D : Derivation ℂ A A) (a : ℂ) :
    IsCompl (End.genEigenspace D.toLinearMap a ⊤)
      (⨆ b : ℂ, ⨆ _ : b ≠ a, End.genEigenspace D.toLinearMap b ⊤) := by
  refine ⟨End.independent_genEigenspace D.toLinearMap ⊤ a, ?_⟩
  rw [codisjoint_iff, ← iSup_split_single (fun b => End.genEigenspace D.toLinearMap b ⊤) a]
  exact End.iSup_maxGenEigenspace_eq_top D.toLinearMap

def proj (D : Derivation ℂ A A) (a : ℂ) : A →ₗ[ℂ] A :=
  Submodule.projection _ _ (complements D a)

theorem proj_weight (D : Derivation ℂ A A) (a : ℂ) (x : A) : Weight D a (proj D a x) :=
  (Submodule.projectionOnto _ _ (complements D a) x).property

theorem Weight.proj_same (h : Weight D a x) : proj D a x = x :=
  Submodule.projection_apply_of_mem_left (complements D a) h

theorem Weight.proj_ne (h : Weight D b x) (he : b ≠ a) : proj D a x = 0 :=
  Submodule.projection_apply_of_mem_right (complements D a) (Submodule.mem_iSup_of_mem b
    (Submodule.mem_iSup_of_mem he h))

@[elab_as_elim] theorem weight_induction (D : Derivation ℂ A A) {P : A → Prop} (x : A)
    (pure : ∀ a x, Weight D a x → P x) (add : ∀ x y, P x → P y → P (x+y)) : P x := by
  have h : x ∈ ⨆ a : ℂ, End.genEigenspace D.toLinearMap a ⊤ := by
    rw [show (⨆ a : ℂ, End.genEigenspace D.toLinearMap a ⊤) = ⊤ from
      End.iSup_maxGenEigenspace_eq_top D.toLinearMap]
    exact Submodule.mem_top
  exact Submodule.iSup_induction (motive := P) _ h pure (pure 0 _ (.zero _ _)) add

theorem proj_map (D : Derivation ℂ A A) (E : Derivation ℂ B B)
    (f : A →ₗ[ℂ] B) (hf : ∀ x, E (f x) = f (D x)) (a : ℂ) (x : A) :
    proj E a (f x) = f (proj D a x) := by
  induction x using weight_induction D with
  | add x y ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]
  | pure b x hx =>
    by_cases h : b = a
    · subst b
      rw [hx.proj_same, (hx.map f hf).proj_same]
    rw [hx.proj_ne h, (hx.map f hf).proj_ne h, map_zero]

theorem proj_diff (D : Derivation ℂ A A) (a : ℂ) (x : A) :
    proj D a (D x) = D (proj D a x) :=
  proj_map D D D.toLinearMap (fun _ => rfl) a x

/-- In the finite jets, a spectral lower bound is closed under
addition. Multiplication adds the two lower bounds. -/
inductive Above (D : Derivation ℂ A A) (k : ℕ) : A → Prop
  | pure {n : ℕ} {x : A} : k ≤ n → Weight D n x → Above D k x
  | add {x y : A} : Above D k x → Above D k y → Above D k (x+y)

variable {i j : ℕ}

omit [FiniteDimensional ℂ A] in
theorem Above.zero (D : Derivation ℂ A A) (i : ℕ) : Above D i 0 :=
  .pure le_rfl (.zero _ _)

omit [FiniteDimensional ℂ A] in
theorem Above.mul (hx : Above D i x) (hy : Above D j y) : Above D (i+j) (x*y) := by
  induction hx with
  | add _ _ ih jh => rw [add_mul]; exact .add ih jh
  | @pure n x hn hw =>
    induction hy with
    | add _ _ ih jh => rw [mul_add]; exact .add ih jh
    | @pure m y hm hv =>
      exact .pure (Nat.add_le_add hn hm) (by rw [Nat.cast_add]; exact hw.mul hv)

theorem Above.vanish (hx : Above D i x) (ha : ∀ n : ℕ, i ≤ n → (n : ℂ) ≠ a) :
    proj D a x = 0 := by
  induction hx with
  | pure h hw => exact hw.proj_ne (ha _ h)
  | add _ _ ih jh => rw [map_add, ih, jh, add_zero]

theorem Above.detect (hx : Above D i x) (hn : x ≠ 0) (hw : Weight D a x) :
    ∃ n : ℕ, i ≤ n ∧ (n : ℂ) = a := by
  by_contra! h
  exact hn (hw.proj_same.symm.trans (hx.vanish h))

theorem Above.convolve (hx : Above D 0 x) (hy : Above D 0 y) (m : ℕ) :
    proj D m (x*y) = ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, proj D q.1 x * proj D q.2 y := by
  induction hx with
  | add _ _ ih jh =>
    simp only [add_mul, map_add, ih, jh, Finset.sum_add_distrib]
  | @pure i x _ hi =>
    induction hy with
    | add _ _ ih jh =>
      simp only [mul_add, map_add, ih, jh, Finset.sum_add_distrib]
    | @pure j y _ hj =>
      have h : Weight D ((i+j : ℕ) : ℂ) (x*y) := by rw [Nat.cast_add]; exact hi.mul hj
      have hz (q : ℕ × ℕ) (hne : q ≠ (i,j)) :
          proj D q.1 x * proj D q.2 y = 0 := by
        by_cases h₁ : i = q.1
        · have h₂ : j ≠ q.2 := fun e => hne (Prod.ext h₁.symm e.symm)
          rw [hj.proj_ne (Nat.cast_injective.ne h₂), mul_zero]
        rw [hi.proj_ne (Nat.cast_injective.ne h₁), zero_mul]
      by_cases he : i+j = m
      · subst m
        rw [Finset.sum_eq_single_of_mem (i,j) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)
          (fun q _ e => hz q e), h.proj_same]
        exact congrArg₂ (· * ·) hi.proj_same.symm hj.proj_same.symm
      rw [h.proj_ne (Nat.cast_injective.ne he)]
      exact (Finset.sum_eq_zero fun q hq => hz q (by
        rintro rfl
        exact he (Finset.HasAntidiagonal.mem_antidiagonal.mp hq))).symm

end Finite

end

end QS.ParticularAlg.Fast.Branch
