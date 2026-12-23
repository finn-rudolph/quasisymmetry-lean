module

public import QS.Proofs.AlgFastBranchVertical
public import QS.Lib.ParticularAlgCollapse
import QS.Lib.AlgFixedVerticalOrder
import QS.Proofs.AlgFastBranchGeneric
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Localization.Submodule
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.LocalRing.LocalSubring
import Mathlib.Tactic.Ring

/-! Local isolation over generic curvature. The centre of a place
is a prime of the affine chart. Test a minimal prime below it using
a new place, then localize inside the original Laurent field. -/

@[expose] public section

namespace QS.FixedVertical

open ParticularAlg ParticularAlg.Fast.Branch MomentField

noncomputable section

variable {k G : Germ} {v w : Place k G} {A : Subalgebra (base k) Germ}

/-- The chart maps to the valuation ring and its closed fibre lies over
the given centre. The inclusion of centres goes from w to v. -/
structure Through (A : Subalgebra (base k) Germ) (v w : Place k G) : Prop where
  bounded : ∀ a ∈ A, OrdGe w.o a 0
  through : ∀ a ∈ A, w.Small a → v.Small a

theorem Through.same (h : Through A v w)
    (res : ∀ x ∈ A, ∃ y ∈ base k, w.Small (x-y)) :
    ∀ x ∈ A, v.Small x → w.Small x := by
  intro x hx sx
  obtain ⟨y,hy,s⟩ := res x hx
  have my : y ∈ A := A.algebraMap_mem (⟨y,hy⟩ : base k)
  have vs := sx.sub (h.through _ (sub_mem hx my) s)
  rw [sub_sub_cancel] at vs
  rwa [vs.unique hy,sub_zero] at s

private theorem centre (h : ∀ a ∈ A, OrdGe v.o a 0) :
    ∃ P : Ideal A.toSubring, P.IsPrime ∧ ∀ x, x ∈ P ↔ v.Small x.val := by
  let P : Ideal A.toSubring := {
    carrier := {x | v.Small x.val}
    zero_mem' := Or.inl rfl
    add_mem' := fun hx hy => Place.Small.add hx hy
    smul_mem' := fun x _ hy => Place.Small.scale hy (h _ x.property) }
  refine ⟨P,⟨?_,fun {_ _} h' => Place.Small.prime h'⟩,fun _ => Iff.rfl⟩
  intro ht
  have hh : v.Small 1 := (show (1:A.toSubring) ∈ P by rw [ht];trivial)
  exact one_ne_zero (hh.unique (one_mem _))

private theorem minimal [Algebra.FiniteType (base k) A] (hg : G ≠ 0)
    {m : A.toSubring} (hm : m.val = G⁻¹)
    {P : Ideal A.toSubring} [P.IsPrime] (hp : ∀ a, a ∈ P ↔ v.Small a.val)
    (iso : ∀ w, Through A v w → ∀ a ∈ A, v.Small a → w.Small a) :
    P ∈ (Ideal.span {m}).minimalPrimes := by
  have pm : m ∈ P := by
    rw [hp,hm]
    exact .inr (by rw [v.order.inv hg,v.pole]; norm_num)
  obtain ⟨Q,hQ,hqp⟩ := Ideal.exists_minimalPrimes_le (P.span_singleton_le_iff_mem.mpr pm)
  have mn : m ≠ 0 := fun e => inv_ne_zero hg (hm.symm.trans (congrArg Subtype.val e))
  obtain ⟨o,ho,pol,cent⟩ :=
    component_order (A := ↥A) (base k) A.val.toRingHom Subtype.val_injective mn hQ
  change o m.val = 1 at pol
  rw [hm,ho.inv hg,neg_eq_iff_eq_neg] at pol
  have unit (a : Germ) (ha : a ∈ base k) (hn : a ≠ 0) : o a = 0 := by
    let x : A.toSubring := ⟨a,A.algebraMap_mem (⟨a,ha⟩ : base k)⟩
    refine le_antisymm (le_of_not_gt fun h => ?_) ((cent x).1.resolve_left hn)
    exact hn (((hp x).mp (hqp ((cent x).2.mp (Or.inr h)))).unique ha)
  let w : Place k G := ⟨o,ho,unit,pol⟩
  have hw : Through A v w := by
    refine ⟨fun a ha => (cent ⟨a,ha⟩).1,fun a ha sa => ?_⟩
    exact (hp ⟨a,ha⟩).mp (hqp ((cent ⟨a,ha⟩).2.mp sa))
  have eq : Q = P := le_antisymm hqp (fun x hx =>
    (cent x).2.mp (iso w hw _ x.property ((hp x).mp hx)))
  rwa [← eq]

/-- On fractions with unit denominator, the quotient rule preserves
both regularity and the property of having zero residue. -/
private theorem local_data {R : Subring Germ} [IsNoetherianRing R]
    {P : Ideal R} [P.IsPrime] {m : R} (pm : P ∈ (Ideal.span {m}).minimalPrimes)
    (hp : ∀ x, x ∈ P ↔ v.Small x.val) (vb : ∀ a ∈ R, OrdGe v.o a 0)
    (D : Derivation ℂ Germ Germ) (hd : ∀ a ∈ R, D a ∈ R ∧ v.Small (D a))
    (hc : ∀ z, algebraMap ℂ Germ z ∈ R) :
    ∃ (B : Subalgebra ℂ Germ) (_ : IsNoetherianRing B) (M : Ideal B) (t : B),
      R ≤ B.toSubring ∧ t.val = m.val ∧
      (∀ a, a ∈ M ↔ v.Small a.val) ∧ (∃ n : ℕ, M^n ≤ Ideal.span {t}) ∧
      ∀ a ∈ B, D a ∈ B ∧ v.Small (D a) := by
  let L := (LocalSubring.ofPrime R P).toSubring
  have sub : R ≤ L := LocalSubring.le_ofPrime R P
  let B : Subalgebra ℂ Germ := { L.toSubsemiring with algebraMap_mem' := fun c => sub (hc c) }
  let f := algebraMap R L
  let M := P.map f
  let _ : IsNoetherianRing L := IsLocalization.isNoetherianRing P.primeCompl L inferInstance
  have mem (a : R) : f a ∈ M ↔ a ∈ P := by
    rw [show M = IsLocalRing.maximalIdeal L from IsLocalization.AtPrime.map_eq_maximalIdeal P L]
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff L P a
  have frac (x : L) : ∃ a b : R, b ∉ P ∧ IsUnit (f b) ∧ x*f b = f a := by
    obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj P.primeCompl x
    exact ⟨a,b,b.property,IsLocalization.map_units L b,he⟩
  have outside (b : R) (hb : b ∉ P) : b.val ≠ 0 ∧ OrdGe v.o b.val⁻¹ 0 := by
    have ns := mt (hp b).mpr hb
    have bn : b.val ≠ 0 := fun he => ns (Or.inl he)
    exact ⟨bn,.inr (by rw [v.order.inv bn]; exact neg_nonneg.mpr (le_of_not_gt fun h =>
      ns (Or.inr h)))⟩
  refine ⟨B,show IsNoetherianRing L from inferInstance,M,f m,sub,rfl,?_,?_,?_⟩
  · intro x
    obtain ⟨a,b,hb,hu,eq⟩ := frac x
    have eq' : x.val*b.val = a.val := congrArg Subtype.val eq
    obtain ⟨bn,bi⟩ := outside b hb
    have equiv : x ∈ M ↔ f a ∈ M := by
      rw [← eq,mul_comm]
      exact (Ideal.unit_mul_mem_iff_mem M hu).symm
    rw [equiv,mem,hp,← eq']
    exact ⟨fun h => by simpa only [mul_comm x.val,inv_mul_cancel_left₀ bn] using h.scale bi,
      fun h => mul_comm b.val x.val ▸ h.scale (vb _ b.property)⟩
  · have eq : (Ideal.span {f m}).radical = M := by
      simpa only [Ideal.map_span,Set.image_singleton] using
        IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes L P (Ideal.span {m}) pm
    obtain ⟨n,hn⟩ := Ideal.exists_radical_pow_le_of_fg (Ideal.span {f m}) (IsNoetherian.noetherian _)
    exact ⟨n,eq ▸ hn⟩
  intro x hx
  obtain ⟨a,b,hb,hu,eq⟩ := frac ⟨x,hx⟩
  have eq' : x*b.val = a.val := congrArg Subtype.val eq
  obtain ⟨bn,bi⟩ := outside b hb
  obtain ⟨c,hc'⟩ := hu.exists_right_inv
  have ib : b.val⁻¹ ∈ L := by
    have hi : b.val*c.val = 1 := congrArg Subtype.val hc'
    rw [inv_eq_of_mul_eq_one_right hi]
    exact c.property
  obtain ⟨da,sa⟩ := hd _ a.property
  obtain ⟨db,sb⟩ := hd _ b.property
  rw [(eq_div_iff bn).mpr eq',D.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul]
  exact ⟨L.mul_mem (pow_mem ib _) (sub (sub_mem (mul_mem b.property da) (mul_mem a.property db))),
    ((sa.scale (vb _ b.property)).sub (sb.scale (vb _ a.property))).scale
      (by simpa using v.order.ge_pow bi 2)⟩

private theorem stable_minimal {C : Type} [CommRing C] [Algebra ℂ C]
    {I : Ideal C} {t : C} (pm : I ∈ (Ideal.span {t}).minimalPrimes)
    {δ : Derivation ℂ C C} (eq : δ t = -2*t) : ∀ a ∈ I, δ a ∈ I := by
  obtain ⟨Q,hQ,hI,hqp,stable⟩ :=
    subprime δ (Opposite.stable_one eq) pm.isPrime pm.le
  have le : I ≤ Q := pm.2 ⟨hQ,hI⟩ hqp
  exact fun a ha => hqp (stable a (le ha))

/-- A minimal prime over the invariant principal ideal is differential.
In particular there is no need to evaluate the angular acceleration
row to compute the derivative on the residue field. -/
private theorem fixed {P : Ideal A.toSubring}
    {m : A.toSubring} (hm : m.val = G⁻¹)
    (hp : ∀ a, a ∈ P ↔ v.Small a.val) (pm : P ∈ (Ideal.span {m}).minimalPrimes)
    (D : Derivation ℂ Germ Germ) (hd : ∀ x ∈ A, D x ∈ A) (dm : D G⁻¹ = -2*G⁻¹)
    (db : ∀ x ∈ base k, v.Small (D x)) (res : ∀ x ∈ A, ∃ y ∈ base k, v.Small (x-y)) :
    ∀ x ∈ A, D x ∈ A ∧ v.Small (D x) := by
  let R := A.restrictScalars ℂ
  let δ := EndPoint.restrict (A := R) (EndPoint.laws D) hd
  let t : R := m
  have eq : δ t = -2*t := by
    apply Subtype.ext
    change D m.val = -2*m.val
    rw [hm,dm]
  have stable := stable_minimal (C := ↥R) (t := t) (I := P) pm eq
  intro x hx
  obtain ⟨y,hy,s⟩ := res x hx
  have hy' : y ∈ A := A.algebraMap_mem (⟨y,hy⟩ : base k)
  let a : R := ⟨x-y,sub_mem hx hy'⟩
  have hs : v.Small (D (x-y)) := (hp (δ a)).mp (stable a ((hp a).mpr s))
  rw [map_sub] at hs
  exact ⟨hd _ hx,by simpa only [sub_add_cancel] using hs.add (db y hy)⟩

/-- At the isolated centre the reciprocal norm generates a primary ideal.
This construction stays inside the given Laurent field. -/
theorem localize [Algebra.FiniteType (base k) A] (hg : G ≠ 0) (hm : G⁻¹ ∈ A)
    (vb : ∀ a ∈ A, OrdGe v.o a 0)
    (res : ∀ w, Through A v w → ∀ x ∈ A, ∃ y ∈ base k, w.Small (x-y))
    (D : Derivation ℂ Germ Germ) (hd : ∀ a ∈ A, D a ∈ A)
    (dm : D G⁻¹ = -2*G⁻¹) (db : ∀ x ∈ base k, v.Small (D x)) :
    ∃ (B : Subalgebra ℂ Germ) (_ : IsNoetherianRing B) (M : Ideal B) (t : B),
      A.toSubring ≤ B.toSubring ∧ t.val = G⁻¹ ∧
      (∀ a, a ∈ M ↔ v.Small a.val) ∧ (∃ n : ℕ, M^n ≤ Ideal.span {t}) ∧
      ∀ a ∈ B, D a ∈ B ∧ v.Small (D a) := by
  let _ : IsNoetherianRing A.toSubring := Algebra.FiniteType.isNoetherianRing (base k) A
  obtain ⟨P,hP,hp⟩ := centre vb
  have h := minimal hg (m := ⟨_,hm⟩) rfl hp (fun w hw => hw.same (res w hw))
  have fs := fixed rfl hp h D hd dm db (res v ⟨vb,fun _ _ => id⟩)
  exact local_data h hp vb D fs (fun c =>
    A.algebraMap_mem (⟨_,(base k).algebraMap_mem c⟩ : base k))

end
end QS.FixedVertical
