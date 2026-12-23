module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.Ring

/-! First-order neighbourhood at the generic point of a differential
curve. The finite generation argument is Nakayama's determinant trick,
with a multiplier outside the prime in place of a unit at each step. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]

namespace Normal

variable (I : Ideal A) [I.IsPrime]

def sat (J : Ideal A) : Ideal A where
  carrier := {x | ∃ r ∉ I, r*x ∈ J}
  zero_mem' := ⟨1,I.primeCompl.one_mem,by rw [mul_zero]; exact zero_mem _⟩
  add_mem' := by
    rintro a b ⟨r,hr,ra⟩ ⟨s,hs,sb⟩
    refine ⟨r*s,I.primeCompl.mul_mem hr hs,?_⟩
    rw [show r*s*(a+b) = s*(r*a)+r*(s*b) by ring]
    exact add_mem (J.mul_mem_left _ ra) (J.mul_mem_left _ sb)
  smul_mem' := by
    rintro a b ⟨r,hr,rb⟩
    exact ⟨r,hr,by rw [smul_eq_mul,mul_left_comm]; exact J.mul_mem_left _ rb⟩

theorem into (J : Ideal A) : J ≤ sat I J :=
  fun x hx => ⟨1,I.primeCompl.one_mem,by rwa [one_mul]⟩

theorem cancel {J : Ideal A} {r x : A} (hr : r ∉ I) (h : r*x ∈ sat I J) : x ∈ sat I J := by
  obtain ⟨s,hs,h⟩ := h
  exact ⟨s*r,I.primeCompl.mul_mem hs hr,by rwa [mul_assoc]⟩

/-- Eliminate one normal generator at a time, keeping the multiplier
outside the prime. Adapted from Mathlib's proof in Finiteness.Nakayama. -/
theorem nakayama [IsDomain A] (s : Set A) (fs : s.Finite) (hs : s ⊆ I)
    (h : I ≤ sat I (I*Ideal.span s)) (c : A) (hc : c ∈ I) : c = 0 := by
  induction s, fs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨r,hr,e⟩ := h hc
    rw [Ideal.span_empty,Ideal.mul_bot,Ideal.mem_bot] at e
    exact (mul_eq_zero.mp e).resolve_left (fun eq => hr (eq ▸ zero_mem _))
  | @insert i s _ _ ih =>
    rw [Set.insert_subset_iff] at hs
    rw [← Set.singleton_union,Ideal.span_union,Ideal.mul_sup] at h
    obtain ⟨r,hr,hi⟩ := h hs.1
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp hi
    obtain ⟨b,hb,rfl⟩ := Submodule.mem_smul_span_singleton.mp hy
    have hu : r-b ∉ I := fun t => hr (by simpa using add_mem t hb)
    have hi' : (r-b)*i ∈ I * Ideal.span s := by
      rw [sub_mul,← e,smul_eq_mul,add_sub_cancel_left]
      exact hz
    refine ih hs.2 ?_
    intro x hx
    obtain ⟨a,ha,ax⟩ := h hx
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp ax
    obtain ⟨d,_,rfl⟩ := Submodule.mem_smul_span_singleton.mp hy
    refine ⟨(r-b)*a,I.primeCompl.mul_mem hu ha,?_⟩
    rw [mul_assoc,← e,mul_add,smul_eq_mul,mul_left_comm (r-b) d]
    exact add_mem (Ideal.mul_mem_left _ _ hi') (Ideal.mul_mem_left _ _ hz)

def second := sat I (I*I)

def proj := Ideal.Quotient.mkₐ ℂ (second I)

theorem zero {x : A} : proj I x = 0 ↔ x ∈ second I :=
  Ideal.Quotient.eq_zero_iff_mem

theorem kill {x y : A} (hx : x ∈ I) (hy : y ∈ I) : proj I x * proj I y = 0 := by
  rw [← map_mul,zero]
  exact into I _ (Ideal.mul_mem_mul hx hy)

theorem inject {x : A} (hx : x ∉ I) {z : A ⧸ second I} (h : proj I x * z = 0) : z = 0 := by
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective z
  change proj I x * proj I y = 0 at h
  rw [← map_mul,zero] at h
  exact (zero I).mpr (cancel I hx h)

theorem proper [IsDomain A] [IsNoetherianRing A] {c : A} (hc : c ∈ I) (cn : c ≠ 0)
    (h : ∀ x ∈ I, proj I x = 0) : False := by
  obtain ⟨s,fs,hs⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian I)
  change Ideal.span s = I at hs
  apply cn
  refine nakayama I s fs (by rw [← Ideal.span_le,hs]) ?_ c hc
  rw [hs]
  exact fun x hx => (zero I).mp (h x hx)

variable (D : Derivation ℂ A A) (stable : ∀ x ∈ I, D x ∈ I)

include stable in
theorem square {x : A} (h : x ∈ I*I) : D x ∈ I*I := by
  change x ∈ I • I at h
  refine Submodule.smul_induction_on h ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,D.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (Ideal.mul_mem_mul ha (stable _ hb)) (Ideal.mul_mem_mul hb (stable _ ha))
  · intro x y hx hy; rw [map_add]; exact add_mem hx hy

include stable in
theorem desc (x : A) (h : proj I x = 0) : proj I (D x) = 0 := by
  rw [zero] at h ⊢
  obtain ⟨r,hr,e⟩ := h
  apply cancel I hr
  have eq := square I D stable e
  rw [D.leibniz,smul_eq_mul,smul_eq_mul] at eq
  have t : x ∈ second I := ⟨r,hr,e⟩
  have v := sub_mem (into I _ eq) ((second I).mul_mem_right (D r) t)
  rwa [add_sub_cancel_right] at v

def diff (stable : ∀ x ∈ I, D x ∈ I) : Derivation ℂ (A ⧸ second I) (A ⧸ second I) :=
  Derivation.liftOfSurjective (f := proj I) Ideal.Quotient.mk_surjective (desc I D stable)

theorem diff_proj (x : A) : diff I D stable (proj I x) = proj I (D x) :=
  Derivation.liftOfSurjective_apply (f := proj I) Ideal.Quotient.mk_surjective (desc I D stable) x

end Normal
end
end QS.LargeTilt
