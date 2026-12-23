module

public import QS.Proofs.AlgLargeTiltArc
public import QS.Proofs.AlgFastBranchAffine
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Specialization on a polynomial curve. We need the whole line at
the original valuation and again when the origin arc is H2. -/

@[expose] public section

namespace QS.LargeTilt

open ParticularAlg.Fast.Branch Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {I : Ideal A} {t : A}

theorem Frame.finite (p : Frame A) : Algebra.FiniteType ℂ p.ring :=
  .adjoin_of_finite (by simp [Frame.coords])

theorem Frame.generates (p : Frame A) : Generates p.self := by
  let M := p.self.ring
  have he : M.map p.ring.val = p.ring := by
    refine le_antisymm ?_ (Algebra.adjoin_le ?_)
    · rintro x ⟨z,_,rfl⟩; exact z.property
    intro x hx
    simp only [Frame.coords,Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨p.self.u,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.v,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.a,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.b,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.s,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.y,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    · exact ⟨p.self.c,Algebra.subset_adjoin (by simp [coords]),rfl⟩
    exact ⟨p.self.l,Algebra.subset_adjoin (by simp [coords]),rfl⟩
  apply top_unique
  intro x _
  have hx : x.val ∈ M.map p.ring.val := by rw [he]; exact x.2
  obtain ⟨z,hz,eq⟩ := hx
  exact (show z = x from Subtype.ext eq) ▸ hz

def Poly (I : Ideal A) (t x : A) := ∃ f : ℂ[X], x-aeval t f ∈ I

namespace Poly

theorem scalar (c : ℂ) : Poly I t (algebraMap ℂ A c) :=
  ⟨C c,by rw [aeval_C,sub_self]; exact zero_mem _⟩

theorem base : Poly I t t := ⟨X,by rw [aeval_X,sub_self]; exact zero_mem _⟩

theorem zero {x} (hx : x ∈ I) : Poly I t x := ⟨0,by rwa [map_zero,sub_zero]⟩

theorem add {x y : A} (hx : Poly I t x) (hy : Poly I t y) : Poly I t (x+y) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  exact ⟨f+g,by rw [map_add,add_sub_add_comm]; exact add_mem hf hg⟩

theorem mul {x y : A} (hx : Poly I t x) (hy : Poly I t y) : Poly I t (x*y) := by
  obtain ⟨f,hf⟩ := hx
  obtain ⟨g,hg⟩ := hy
  refine ⟨f*g,?_⟩
  rw [map_mul,show x*y-aeval t f*aeval t g = y*(x-aeval t f)+aeval t f*(y-aeval t g) by ring]
  exact add_mem (I.mul_mem_left _ hf) (I.mul_mem_left _ hg)

theorem line [Algebra.FiniteType ℂ A] (full : ∀ x, Poly I t x)
    (generic : ∀ f : ℂ[X], aeval t f ∈ I → f = 0) (k : ℂ) :
    ∃ χ : A →ₐ[ℂ] ℂ, I ≤ RingHom.ker χ ∧ χ t = k := by
  let J := I ⊔ Ideal.span {t-algebraMap ℂ A k}
  have proper : J ≠ ⊤ := by
    intro he
    obtain ⟨a,ha,b,hb,ab⟩ := Submodule.mem_sup.mp (show (1:A) ∈ J by rw [he]; trivial)
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hb
    obtain ⟨f,hf⟩ := full z
    have H := generic (1-(X-C k)*f) (by
      rw [map_sub,map_one,map_mul,map_sub,aeval_X,aeval_C,← ab,
        add_sub_assoc,← mul_sub]
      exact add_mem ha (I.mul_mem_left _ hf))
    have := congrArg (Polynomial.eval k) H
    simp at this
  obtain ⟨χ,hχ⟩ := point J proper
  refine ⟨χ,fun x hx => hχ x (Ideal.mem_sup_left hx),?_⟩
  have z := hχ (t-algebraMap ℂ A k) (Ideal.mem_sup_right (Ideal.subset_span rfl))
  rw [map_sub,sub_eq_zero,χ.commutes] at z
  exact z

end Poly

def Origin (p : Frame A) (χ : A →ₐ[ℂ] ℂ) : Prop :=
  χ p.u = 0 ∧ χ p.v = 0 ∧ χ p.a = 0 ∧ χ p.b = 0 ∧ χ p.s = 0 ∧
  χ p.y = 0 ∧ χ p.c = 0 ∧ χ p.l = 0

theorem origin_of_axis [Algebra.FiniteType ℂ A] (gen : Generates p)
    (generic : ∀ f : ℂ[X], aeval p.l f ∈ I → f = 0)
    (u : p.u ∈ I) (v : p.v ∈ I) (a : p.a ∈ I) (b : p.b ∈ I)
    (s : p.s ∈ I) (y : p.y ∈ I) (c : p.c ∈ I) :
    ∃ χ : A →ₐ[ℂ] ℂ, Origin p χ := by
  have full := gen.induct (Poly I p.l) Poly.scalar (fun _ _ => Poly.add) (fun _ _ => Poly.mul)
    (.zero u) (.zero v) (.zero a) (.zero b) (.zero s) (.zero y) (.zero c) .base
  obtain ⟨χ,hχ,hl⟩ := Poly.line full generic 0
  exact ⟨χ,hχ u,hχ v,hχ a,hχ b,hχ s,hχ y,hχ c,hl⟩

end
end QS.LargeTilt
