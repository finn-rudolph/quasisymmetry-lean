module

public import QS.Lib.ParticularAlgTie
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace QS.ParticularAlg.Signed

open LaurentSeries Joint Speed Tilt

noncomputable section

variable {V : ValuationSubring Germ} {k x p T j g n i b pp d f H y : Germ}
  {A : Subalgebra ℂ Germ} {δ : Derivation ℂ Germ Germ}

structure Read (A : Subalgebra ℂ Germ) (V : ValuationSubring Germ) (a b : Germ) : Prop where
  mem : a ∈ A
  near : Near V.valuation a b

namespace Read

variable {a b c e : Germ}

theorem add (h : Read A V a b) (g : Read A V c e) : Read A V (a+c) (b+e) :=
  ⟨add_mem h.mem g.mem,h.near.add g.near⟩

theorem sub (h : Read A V a b) (g : Read A V c e) : Read A V (a-c) (b-e) :=
  ⟨sub_mem h.mem g.mem,h.near.sub g.near⟩

theorem mul (h : Read A V a b) (g : Read A V c e) : Read A V (a*c) (b*e) :=
  ⟨mul_mem h.mem g.mem,h.near.mul g.near⟩

theorem pow (h : Read A V a b) (n : ℕ) : Read A V (a^n) (b^n) :=
  ⟨pow_mem h.mem n,h.near.pow n⟩

theorem neg (h : Read A V a b) : Read A V (-a) (-b) :=
  ⟨neg_mem h.mem,h.near.neg⟩

theorem num (n : ℕ) [n.AtLeastTwo] : Read A V (OfNat.ofNat n) (OfNat.ofNat n) :=
  ⟨ofNat_mem _ _, Near.num n _⟩

theorem small (h : Read A V a 0) : V.valuation a < 1 := by
  simpa only [sub_zero] using h.near.diff

end Read

def cone (k x p T g : Germ) :=
  Algebra.adjoin ℂ {a | a ∈ alg k ∨ a=x⁻¹ ∨ a=p⁻¹ ∨ a=T*p⁻¹ ∨ a=g}

structure Cone (V : ValuationSubring Germ) (k x p T j g : Germ) : Prop where
  pole : Pole k x V
  sign : Sign j
  large : 1 < V.valuation p
  polar : Near V.valuation (T*p⁻¹) (-j)
  small : Near V.valuation g 0
  form : g=x*p⁻¹ ∨ g=p*x⁻¹^2 ∨ g=p*x⁻¹

namespace Cone

variable (h : Cone V k x p T j g)

include h

theorem base {a : Germ} (ha : a ∈ alg k) : Read (cone k x p T g) V a a :=
  ⟨Algebra.subset_adjoin (.inl ha), h.pole.base ha⟩

theorem l : Read (cone k x p T g) V x⁻¹ 0 :=
  ⟨Algebra.subset_adjoin (.inr (.inl rfl)), h.pole.inverse⟩

theorem c : Read (cone k x p T g) V p⁻¹ 0 :=
  ⟨Algebra.subset_adjoin (.inr (.inr (.inl rfl))),
    Near.zero (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ h.large)⟩

theorem t : Read (cone k x p T g) V (T*p⁻¹) (-j) :=
  ⟨Algebra.subset_adjoin (.inr (.inr (.inr (.inl rfl)))), h.polar⟩

theorem z : Read (cone k x p T g) V g 0 :=
  ⟨Algebra.subset_adjoin (.inr (.inr (.inr (.inr rfl)))), h.small⟩

theorem pn : p ≠ 0 := by have := h.large; rintro rfl; simp at this

theorem fading {L U : Germ} (hx : δ x = L*x) (hp : δ p = U*p)
    (hl : Read (cone k x p T g) V L 0) (hu : Read (cone k x p T g) V U 1)
    (ht : Read (cone k x p T g) V (δ (T*p⁻¹)) 0)
    (hk : ∀ a ∈ alg k, Read (cone k x p T g) V (δ a) 0) :
    Fading k V δ (cone k x p T g) := by
  refine ⟨fun _ ha => (h.base ha).mem,?_⟩
  intro a ha
  have hd : ∀ z ∈ cone k x p T g, Read (cone k x p T g) V z z ∧
      Read (cone k x p T g) V (δ z) 0 := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem z hz =>
      have dl : δ x⁻¹ = -(x⁻¹*L) := by
        rw [δ.leibniz_inv,smul_eq_mul,hx]
        have := h.pole.x_ne
        field_simp
      have dc : δ p⁻¹ = -(p⁻¹*U) := by
        rw [δ.leibniz_inv,smul_eq_mul,hp]
        have := h.pn
        field_simp
      rcases hz with hz | hz | hz | hz | hz
      · exact ⟨h.base hz,hk z hz⟩
      · subst z; refine ⟨⟨h.l.mem,Near.refl h.l.near.le⟩,?_⟩
        rw [dl]
        simpa only [zero_mul,neg_zero] using (h.l.mul hl).neg
      · subst z; refine ⟨⟨h.c.mem,Near.refl h.c.near.le⟩,?_⟩
        rw [dc]
        simpa only [zero_mul,neg_zero] using (h.c.mul hu).neg
      · subst z; exact ⟨⟨h.t.mem,Near.refl h.t.near.le⟩,ht⟩
      · subst z; refine ⟨⟨h.z.mem,Near.refl h.z.near.le⟩,?_⟩
        rcases h.form with he | he | he
        · have hh : δ g = g*(L-U) := by
            rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,hx,dc]
            ring
          rw [hh]
          simpa only [zero_mul] using h.z.mul (hl.sub hu)
        · have hh : δ g = g*(U-2*L) := by
            rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,hp,Origin.d_sq,dl]
            ring
          rw [hh]
          simpa only [zero_mul] using h.z.mul (hu.sub ((Read.num 2).mul hl))
        · have hh : δ g = g*(U-L) := by
            rw [he,δ.leibniz,smul_eq_mul,smul_eq_mul,hp,dl]
            ring
          rw [hh]
          simpa only [zero_mul] using h.z.mul (hu.sub hl)
    | algebraMap a =>
      rw [δ.map_algebraMap]
      exact ⟨h.base (const_mem k _),h.base (zero_mem _)⟩
    | add _ _ _ _ h₁ h₂ =>
      refine ⟨h₁.1.add h₂.1,?_⟩
      rw [map_add]
      simpa only [zero_add] using h₁.2.add h₂.2
    | mul _ _ _ _ h₁ h₂ =>
      refine ⟨h₁.1.mul h₂.1,?_⟩
      rw [δ.leibniz,smul_eq_mul,smul_eq_mul]
      simpa only [mul_zero,zero_add] using (h₁.1.mul h₂.2).add (h₂.1.mul h₁.2)
  exact ⟨(hd a ha).2.mem,(hd a ha).2.small⟩

end Cone

end

end QS.ParticularAlg.Signed
