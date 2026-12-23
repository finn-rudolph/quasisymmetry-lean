module

public import QS.Proofs.AlgFastBranchWeights
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! Positive integral weights on the cotangent space imply that
the n-th generalized weight injects into the jets through order n.
This works at a singular point and allows Jordan blocks above weight one. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

structure Fixed (A : Type) [CommRing A] [Algebra ℂ A] where
  m : Ideal A
  D : Derivation ℂ A A
  stable : ∀ x ∈ m, D x ∈ m
  residue : ∀ x, ∃ c : ℂ, x - algebraMap ℂ A c ∈ m
  finite : ∀ n : ℕ, FiniteDimensional ℂ (A ⧸ m^n)

namespace Fixed

variable (p : Fixed A) {i j k : ℕ} {x : A}

theorem preserves (n : ℕ) {x : A} (hx : x ∈ p.m^n) : p.D x ∈ p.m^n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [p.D.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
      exact add_mem (Ideal.mul_mem_mul ha (p.stable _ hb)) (Ideal.mul_mem_mul (ih ha) hb)
    · intro _ _ h₁ h₂;  rw [map_add]; exact add_mem h₁ h₂

def q (n : ℕ) : A →ₐ[ℂ] A ⧸ p.m^n := Ideal.Quotient.mkₐ ℂ _

theorem onto (n : ℕ) : Function.Surjective (p.q n) := Ideal.Quotient.mkₐ_surjective ℂ _

theorem vanish {n : ℕ} : p.q n x = 0 ↔ x ∈ p.m^n := Ideal.Quotient.eq_zero_iff_mem

def vector (n : ℕ) : (A ⧸ p.m^n) →ₗ[ℂ] (A ⧸ p.m^n) :=
  ((p.m^n : Ideal A).restrictScalars ℂ).liftQ ((p.q n).toLinearMap.comp p.D.toLinearMap)
    (fun _ hx => (p.vanish).mpr (p.preserves n hx))

def jet (n : ℕ) : Derivation ℂ (A ⧸ p.m^n) (A ⧸ p.m^n) :=
  Derivation.mk' (p.vector n) (by
    intro x y
    obtain ⟨a,rfl⟩ := p.onto n x
    obtain ⟨b,rfl⟩ := p.onto n y
    rw [← map_mul]
    change p.q n (p.D (a*b)) = p.q n a • p.q n (p.D b) + p.q n b • p.q n (p.D a)
    rw [p.D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul]
    rfl)

theorem jet_q (n : ℕ) (x : A) : p.jet n (p.q n x) = p.q n (p.D x) := rfl

def cut (h : i ≤ j) : (A ⧸ p.m^j) →ₐ[ℂ] (A ⧸ p.m^i) :=
  Ideal.Quotient.factorₐ ℂ (Ideal.pow_le_pow_right h)

theorem cut_q (h : i ≤ j) (x : A) : p.cut h (p.q j x) = p.q i x := rfl

theorem cut_jet (h : i ≤ j) (y : A ⧸ p.m^j) :
    p.jet i (p.cut h y) = p.cut h (p.jet j y) := by
  obtain ⟨x,rfl⟩ := p.onto j y
  rfl

def part (n : ℕ) (a : ℂ) : (A ⧸ p.m^n) →ₗ[ℂ] (A ⧸ p.m^n) :=
  @proj _ _ _ (p.finite n) (p.jet n) a

theorem part_cut (h : i ≤ j) (a : ℂ) (y : A ⧸ p.m^j) :
    p.part i a (p.cut h y) = p.cut h (p.part j a y) := by
  let _ := p.finite i
  let _ := p.finite j
  exact proj_map (p.jet j) (p.jet i) (p.cut h).toLinearMap (p.cut_jet h) a y

structure Positive : Prop where
  cotangent : ∀ x ∈ p.m, Above (p.jet 2) 1 (p.q 2 x)
  simple : ∀ x, p.jet 2 (p.part 2 1 x) = p.part 2 1 x

private theorem lift (n : ℕ) (hn : 2 ≤ n) (y : A ⧸ p.m^2) (hy : Above (p.jet 2) 1 y) :
    ∃ x : A, Above (p.jet n) 1 (p.q n x) ∧ p.q 2 x = y := by
  let _ := p.finite 2
  let _ := p.finite n
  induction hy with
  | @pure i y hi hw =>
    obtain ⟨x,rfl⟩ := p.onto 2 y
    obtain ⟨b,hb⟩ := p.onto n (p.part n i (p.q n x))
    refine ⟨b, .pure hi (by rw [hb]; exact proj_weight (p.jet n) _ _), ?_⟩
    rw [← p.cut_q hn, hb, ← p.part_cut, p.cut_q]
    exact hw.proj_same
  | add _ _ ih jh =>
    obtain ⟨x,hx,rfl⟩ := ih
    obtain ⟨y,hy,rfl⟩ := jh
    exact ⟨x+y, by rw [map_add]; exact .add hx hy, map_add _ _ _⟩

variable {p} (h : p.Positive)
include h

private theorem approx (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hx : x ∈ p.m^k) :
    ∃ y : A, Above (p.jet n) k (p.q n y) ∧ x-y ∈ p.m^(k+1) := by
  induction k, hk using Nat.le_induction generalizing x with
  | base =>
    rw [pow_one] at hx
    obtain ⟨y,hy,he⟩ := p.lift n hn _ (h.cotangent x hx)
    exact ⟨y,hy,(p.vanish).mp (by rw [map_sub, he, sub_self])⟩
  | succ k hk ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨y,hy,hay⟩ := ih ha
      obtain ⟨z,hz,he⟩ := p.lift n hn _ (h.cotangent b hb)
      have hbz : b-z ∈ p.m^2 := p.vanish.mp (by rw [map_sub, he, sub_self])
      have hym : y ∈ p.m^k := by
        simpa using sub_mem ha (Ideal.pow_le_pow_right (Nat.le_succ k) hay)
      refine ⟨y*z,by rw [map_mul]; exact hy.mul hz,?_⟩
      rw [show a*b-y*z = (a-y)*b + y*(b-z) by ring]
      have h₁ := Ideal.mul_mem_mul hay hb
      have h₂ := Ideal.mul_mem_mul hym hbz
      rw [← pow_succ] at h₁
      rw [← pow_add] at h₂
      exact add_mem h₁ h₂
    · intro a b ih jh
      obtain ⟨x,hx,ha⟩ := ih
      obtain ⟨y,hy,hb⟩ := jh
      refine ⟨x+y, by rw [map_add]; exact .add hx hy, ?_⟩
      rw [add_sub_add_comm]
      exact add_mem ha hb

theorem Positive.high {x : A} (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : 1 ≤ k) (hx : x ∈ p.m^k) :
    Above (p.jet n) k (p.q n x) := by
  by_cases hk' : n ≤ k
  · rw [p.vanish.mpr (Ideal.pow_le_pow_right hk' hx)]
    exact .zero _ _
  obtain ⟨y,hy,he⟩ := approx h n hn k hk hx
  have hr := Positive.high n hn (k+1) (by omega) he
  have low {i j : ℕ} (hij : i ≤ j) {x} (hh : Above (p.jet n) j x) : Above (p.jet n) i x := by
    induction hh with
    | pure h₁ h₂ => exact .pure (hij.trans h₁) h₂
    | add _ _ ih jh => exact .add ih jh
  simpa only [map_sub, sub_add_cancel] using (low (Nat.le_succ _) hr).add hy
termination_by n-k
decreasing_by omega

theorem Positive.all (n : ℕ) (hn : 2 ≤ n) (x : A) : Above (p.jet n) 0 (p.q n x) := by
  obtain ⟨c,hc⟩ := p.residue x
  have hh := h.high n hn 1 (by decide) (x := x - algebraMap ℂ A c) (by rwa [pow_one])
  have hy : Above (p.jet n) 0 (p.q n (x - algebraMap ℂ A c)) := by
    suffices hh' : ∀ y, Above (p.jet n) 1 y → Above (p.jet n) 0 y from hh' _ hh
    intro y hy
    induction hy with
    | pure _ hw => exact .pure (Nat.zero_le _) hw
    | add _ _ ih jh => exact .add ih jh
  have hs : Above (p.jet n) 0 (p.q n (algebraMap ℂ A c)) := by
    rw [(p.q n).commutes]
    exact .pure (le_refl 0) (by rw [Nat.cast_zero]; exact .scalar _ _)
  simpa only [map_sub, sub_add_cancel] using hy.add hs

end Fixed

end

end QS.ParticularAlg.Fast.Branch
