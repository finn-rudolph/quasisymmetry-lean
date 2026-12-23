module

public import QS.Proofs.AlgIsotropicApproach
public import QS.Proofs.AlgFastBranchFaces
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! A finite isotropic direction gives a prime of the tilted locus.
No differential assumption on the place is used. -/

@[expose] public section

namespace QS.Isotropic

open AngularHOne ParticularAlg ParticularAlg.Fast.Branch MomentField

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A] {p : Frame A}
    {k G : Germ} {v : Place k G}

theorem finite_prime (gen : Generates p) (φ : A →ₐ[ℂ] Germ)
    (hx : OrdGe v.o (φ p.x) 0) (ht : OrdGe v.o (φ p.t) 0) (ha : OrdGe v.o (φ p.a) 0)
    (hb : OrdGe v.o (φ p.b) 0) (hs : OrdGe v.o (φ p.s) 0)
    (hy : v.Small (φ p.y)) (hc : v.Small (φ p.c)) (hl : OrdGe v.o (φ p.l) 0) :
    ∃ Q : Ideal A, Q.IsPrime ∧ ∀ x, x ∈ Q ↔ v.Small (φ x) := by
  have b : ∀ a, OrdGe v.o (φ a) 0 := by
    refine gen.induct _ ?_ ?_ ?_ hx ht ha hb hs hy.bounded hc.bounded hl
    · intro c; rw [φ.commutes]; exact v.bounded ((base k).algebraMap_mem c)
    · intro x y a b; rw [map_add]; exact v.order.ge_add a b
    intro x y a b; rw [map_mul]; simpa only [add_zero] using v.order.ge_mul a b
  let Q : Ideal A := {
    carrier := {x | v.Small (φ x)}
    zero_mem' := Or.inl (map_zero φ)
    add_mem' := fun {x y} a b => by
      change v.Small (φ (x+y))
      rw [map_add]; exact Place.Small.add a b
    smul_mem' := fun x y h => by
      change v.Small (φ (x*y))
      rw [map_mul]; exact Place.Small.scale h (b x) }
  refine ⟨Q,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro h
    have e : v.Small (φ 1) := show (1:A) ∈ Q from h.symm ▸ (Submodule.mem_top : (1:A) ∈ (⊤ : Ideal A))
    rw [map_one] at e
    exact one_ne_zero (e.unique (one_mem _))
  intro x y h
  change v.Small (φ (x*y)) at h
  rw [map_mul] at h
  exact h.prime

theorem finite_iso (gen : Generates p) (φ : A →ₐ[ℂ] Germ)
    (exclude : ∀ Q : Ideal A, Q.IsPrime → p.tilt ≤ Q → p.x ∈ Q)
    {j T B S : Germ} (hj : j ∈ base k) (hj2 : j^2 = -1)
    (t : φ p.t = j*T) (b : φ p.b = -j*B) (s : φ p.s = -j*S)
    (hx : OrdGe v.o (φ p.x) 0) (ht : OrdGe v.o T 0) (ha : OrdGe v.o (φ p.a) 0)
    (hb : OrdGe v.o B 0) (hs : OrdGe v.o S 0)
    (hy : v.Small (φ p.y)) (hc : v.Small (φ p.c)) (hl : OrdGe v.o (φ p.l) 0)
    (ang : v.Small (T+j)) (spin : v.Small (B-j*(φ p.a+2)))
    (conic : v.Small (4*φ p.a+φ p.a*φ p.x+φ p.x))
    (acc : v.Small (2*S-j*(φ p.x*(1+φ p.a)+4*φ p.a-4*φ p.a^2-8))) :
    v.Small (φ p.x) := by
  have hT : OrdGe v.o (φ p.t) 0 := by
    rw [t]; simpa only [add_zero] using v.order.ge_mul (v.bounded hj) ht
  have hB : OrdGe v.o (φ p.b) 0 := by
    rw [b]; simpa only [add_zero] using v.order.ge_mul (v.bounded (neg_mem hj)) hb
  have hS : OrdGe v.o (φ p.s) 0 := by
    rw [s]; simpa only [add_zero] using v.order.ge_mul (v.bounded (neg_mem hj)) hs
  obtain ⟨Q,pr,mem⟩ := finite_prime gen φ hx hT ha hB hS hy hc hl
  have bb : v.Small (φ p.b-(2+φ p.a)) := by
    rw [b,show -j*B-(2+φ p.a) = -j*(B-j*(φ p.a+2)) by linear_combination -(φ p.a+2)*hj2]
    exact spin.times _ (neg_mem hj)
  apply (mem _).mp
  apply exclude Q pr
  apply Ideal.span_le.mpr
  intro z hz
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
  apply (mem z).mpr
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · exact hc
  · exact hy
  · rw [map_sub,map_one,t,show j*T-1 = j*(T+j) by linear_combination -hj2]
    exact ang.times _ hj
  · rw [map_add,map_mul,map_add,map_ofNat,show (4+φ p.x)*φ p.a+φ p.x =
        4*φ p.a+φ p.a*φ p.x+φ p.x by ring]
    exact conic
  · rw [map_sub,map_add,map_ofNat]; exact bb
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,s]
  have e := ((acc.times _ (neg_mem hj)).add (bb.two.two)).add conic
  rw [show -j*(2*S-j*(φ p.x*(1+φ p.a)+4*φ p.a-4*φ p.a^2-8))+
      2*(2*(φ p.b-(2+φ p.a)))+(4*φ p.a+φ p.a*φ p.x+φ p.x) =
      2*(-j*S+2*φ p.b-2*φ p.a*(1-φ p.a)) by
        linear_combination (φ p.x*(1+φ p.a)+4*φ p.a-4*φ p.a^2-8)*hj2] at e
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ Germ).injective
  exact e.prime.resolve_left (fun h => (by norm_num : (2:Germ) ≠ 0) (h.unique (ofNat_mem _ _)))

end
end QS.Isotropic
