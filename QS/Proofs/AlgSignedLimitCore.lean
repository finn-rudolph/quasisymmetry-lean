module

public import QS.Lib.ParticularAlgCollapse
public import QS.Lib.ParticularAlgDependence
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Tactic.Ring

/-! The largest differential ideal inside a prime is prime in characteristic
zero. We use this for a small subalgebra of a valuation ring. The ambient
arclength derivative need not preserve the entire valuation ring. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  (δ : Derivation ℂ A A) (P : Ideal A)

def core : Ideal A where
  carrier := {a | ∀ n : ℕ, δ^[n] a ∈ P}
  add_mem' := by
    intro a b ha hb n
    rw [show δ^[n] (a+b) = δ^[n] a + δ^[n] b by
      induction n with
      | zero => rfl
      | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]]
    exact P.add_mem (ha n) (hb n)
  zero_mem' := by
    intro n
    rw [Function.iterate_fixed (map_zero δ)]
    exact P.zero_mem
  smul_mem' := by
    intro a b hb n
    change δ^[n] (a*b) ∈ P
    induction n generalizing a b with
    | zero => exact P.mul_mem_left a (hb 0)
    | succ n ih =>
      rw [Function.iterate_succ_apply,δ.leibniz,smul_eq_mul,smul_eq_mul]
      have hi : δ^[n] (a * δ b + b * δ a) = δ^[n] (a * δ b) + δ^[n] (b * δ a) := by
        clear ih
        induction n with
        | zero => rfl
        | succ n ih => simp only [Function.iterate_succ_apply',ih,map_add]
      rw [hi,mul_comm b]
      exact P.add_mem (@ih a (δ b) (fun m => hb (m+1))) (@ih (δ a) b hb)

variable {δ P}

theorem core_diff {a : A} (ha : a ∈ core δ P) : δ a ∈ core δ P :=
  fun n => ha (n+1)

theorem core_mem {a : A} (ha : a ∈ core δ P) : a ∈ P := ha 0

theorem core_le {I : Ideal A} (hi : I ≤ P) (hs : ∀ a ∈ I, δ a ∈ I) :
    I ≤ core δ P := by
  intro x hx n
  apply hi
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply']; exact hs _ ih

private theorem binomial (a b : A) (n : ℕ) :
    δ^[n] (a*b) = ∑ i ∈ Finset.range (n+1),
      (n.choose i : A) * δ^[i] a * δ^[n-i] b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',ih,map_sum]
    let f := fun i => (n.choose i : A) * δ^[i+1] a * δ^[n-i] b
    let g := fun i => (n.choose i : A) * δ^[i] a * δ^[n-i+1] b
    have h : ∀ i : ℕ, δ ((n.choose i : A) * δ^[i] a * δ^[n-i] b) = f i + g i := by
      intro i
      simp only [f,g,δ.leibniz,δ.map_natCast,smul_eq_mul,Function.iterate_succ_apply']
      ring
    simp only [h,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' g,Finset.sum_range_succ f,Finset.sum_range_succ' _ (n+1),
      Finset.sum_range_succ _ n]
    have he : ∀ i ∈ Finset.range n,
        ((n+1).choose (i+1) : A) * δ^[i+1] a * δ^[n+1-(i+1)] b = f i + g (i+1) := by
      intro i hi
      have := Finset.mem_range.mp hi
      simp only [f,g,Nat.choose_succ_succ,Nat.cast_add,Nat.add_sub_add_right,
        show n-(i+1)+1=n-i by omega]
      ring
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib]
    simp only [f,g,Nat.choose_self,Nat.choose_zero_right,Nat.cast_one,Nat.sub_self,Nat.sub_zero]
    ring

theorem core_prime (h : P.IsPrime) : (core δ P).IsPrime := by
  classical
  refine ⟨fun ht => h.ne_top (top_unique (ht ▸ (show core δ P ≤ P from fun _ e => core_mem e)
    : ⊤ ≤ P)), ?_⟩
  intro a b hab
  by_contra! hn
  have first (x : A) (hx : x ∉ core δ P) :
      ∃ i : ℕ, δ^[i] x ∉ P ∧ ∀ j < i, δ^[j] x ∈ P := by
    have ex : ∃ i : ℕ, δ^[i] x ∉ P := not_forall.mp hx
    exact ⟨Nat.find ex, Nat.find_spec ex, fun j hj => not_not.mp (Nat.find_min ex hj)⟩
  obtain ⟨m,hm,ha⟩ := first a hn.1
  obtain ⟨n,hn,hb⟩ := first b hn.2
  have hs := hab (m+n)
  rw [binomial] at hs
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : m < m+n+1))] at hs
  have hr := P.sub_mem hs (P.sum_mem (f := fun i => ((m+n).choose i : A) * δ^[i] a * δ^[m+n-i] b) (t := (Finset.range (m+n+1)).erase m) (by
    intro i hi
    have hne := (Finset.mem_erase.mp hi).1
    have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hi).2
    rcases lt_or_gt_of_ne hne with h₁ | h₂
    · exact P.mul_mem_right _ (P.mul_mem_left _ (ha i h₁))
    · exact P.mul_mem_left _ (hb _ (by omega))))
  rw [add_sub_cancel_right, Nat.add_sub_cancel_left] at hr
  have hc := (h.mem_or_mem ((h.mem_or_mem hr).resolve_right hn)).resolve_right hm
  have hu : IsUnit (((m+n).choose m : ℕ) : A) := by
    rw [← map_natCast (algebraMap ℂ A)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')).map _
  exact h.ne_top (Ideal.eq_top_of_isUnit_mem _ hc hu)

end

end

end QS.ParticularAlg.ConicEnd

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ} {D : Derivation ℂ Germ Germ}

def tiny (V : ValuationSubring Germ) (hb : ∀ a ∈ A, V.valuation a ≤ 1) : Ideal A where
  carrier := {a | V.valuation (a : Germ) < 1}
  zero_mem' := by change V.valuation 0 < 1; simp
  add_mem' := fun {_ _} h₁ h₂ => V.valuation.map_add_lt h₁ h₂
  smul_mem' := by
    intro a b h
    change V.valuation ((a : Germ) * b) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (hb a a.property)).trans_lt h

theorem tiny_prime (hb : ∀ a ∈ A, V.valuation a ≤ 1) : (tiny V hb).IsPrime := by
  constructor
  · intro h
    have hm : (1 : A) ∈ tiny V hb := h.symm ▸ Submodule.mem_top
    change V.valuation 1 < 1 at hm
    simp at hm
  · intro a b h
    change V.valuation ((a : Germ) * b) < 1 at h
    rw [map_mul] at h
    by_contra! hn
    exact h.not_ge (one_le_mul_of_one_le_of_one_le (not_lt.mp hn.1) (not_lt.mp hn.2))

/-- The differential core kills every invariant pair of small generators. -/
theorem paired (hs : Stable A D) (hb : ∀ a ∈ A, V.valuation a ≤ 1)
    {a b : A} (ha : V.valuation a.val < 1) (hb' : V.valuation b.val < 1)
    (da : ∃ t : A, restrict (laws D) hs a = a*t)
    (db : ∃ t u : A, restrict (laws D) hs b = b*t+a*u) :
    a ∈ core (A := ↥A) (restrict (laws D) hs) (tiny V hb) ∧ b ∈ core (A := ↥A) (restrict (laws D) hs) (tiny V hb) := by
  obtain ⟨t,ht⟩ := da
  obtain ⟨u,v,hu⟩ := db
  let δ := restrict (laws D) hs
  let I := Ideal.span ({a,b} : Set A)
  have haI : a ∈ I := Ideal.subset_span (Set.mem_insert _ _)
  have hbI : b ∈ I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have h : I ≤ core (A := ↥A) δ (tiny V hb) := by
    refine core_le (A := ↥A) (Ideal.span_le.mpr ?_) ?_
    · rintro _ (rfl | he)
      · exact ha
      · rw [Set.mem_singleton_iff] at he
        subst_vars
        exact hb'
    intro x hx
    obtain ⟨p,q,rfl⟩ := Ideal.mem_span_pair.mp hx
    change δ (p*a+q*b) ∈ I
    rw [map_add,δ.leibniz,δ.leibniz,show δ a = _ from ht,show δ b = _ from hu]
    simp only [smul_eq_mul]
    exact I.add_mem (I.add_mem (I.mul_mem_left _ (I.mul_mem_right _ haI)) (I.mul_mem_right _ haI))
      (I.add_mem (I.mul_mem_left _ (I.add_mem (I.mul_mem_right _ hbI) (I.mul_mem_right _ haI)))
        (I.mul_mem_right _ hbI))
  exact ⟨h haI,h hbI⟩

private theorem quotient_domain {B : Type} [CommRing B] [Algebra ℂ B] (δ : Derivation ℂ B B)
    (I : Ideal B) (hI : I.IsPrime) (hs : ∀ x ∈ I, δ x ∈ I) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R) (_ : IsDomain R)
      (π : B →ₐ[ℂ] R) (d : Derivation ℂ R R), Function.Surjective π ∧
        (∀ x, π x = 0 ↔ x ∈ I) ∧ ∀ x, d (π x) = π (δ x) := by
  let π := Ideal.Quotient.mkₐ ℂ (A := B) I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hz (x : B) : π x = 0 ↔ x ∈ I := Ideal.Quotient.eq_zero_iff_mem
  have he (x : B) (hx : π x = 0) : π (δ x) = 0 := (hz _).mpr (hs x ((hz x).mp hx))
  exact ⟨B ⧸ I, inferInstance, inferInstance, Ideal.Quotient.isDomain (hI := hI) I, π,
    Derivation.liftOfSurjective hπ he, hπ, hz, Derivation.liftOfSurjective_apply hπ he⟩

theorem project (hs : Stable A D) (hb : ∀ a ∈ A, V.valuation a ≤ 1)
    {a b : Germ} (ma : a ∈ A) (mb : b ∈ A)
    (ha : V.valuation a < 1) (hb' : V.valuation b < 1)
    (da : ∃ t ∈ A, D a = a*t)
    (db : ∃ t ∈ A, ∃ u ∈ A, D b = b*t+a*u) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (_ : IsDomain R) (q : Collapse A V D R), Function.Surjective q.proj ∧
        Image q a 0 ∧ Image q b 0 := by
  let δ := restrict (laws D) hs
  let I : Ideal A := core (A := ↥A) δ (tiny V hb)
  obtain ⟨R,_,_,_,π,Δ,hπ,hz,hl⟩ := quotient_domain (B := ↥A) δ I
    (core_prime (A := ↥A) (tiny_prime hb)) (fun _ e => core_diff (A := ↥A) e)
  have hm (x : A) (hx : π x = 0) : V.valuation x.val < 1 := core_mem (A := ↥A) ((hz x).mp hx)
  obtain ⟨t,mt,ht⟩ := da
  obtain ⟨u,mu,v,mv,hu⟩ := db
  obtain ⟨hp,hq⟩ := paired hs hb (a := ⟨a,ma⟩) (b := ⟨b,mb⟩) ha hb'
    ⟨⟨t,mt⟩,Subtype.ext ht⟩ ⟨⟨u,mu⟩,⟨v,mv⟩,Subtype.ext hu⟩
  exact ⟨R, inferInstance, inferInstance, inferInstance,
    ⟨π,Δ,hs,hl,hm,hb⟩,hπ,⟨ma,(hz _).mpr hp⟩,⟨mb,(hz _).mpr hq⟩⟩

end

end QS.ParticularAlg.ConicEnd
