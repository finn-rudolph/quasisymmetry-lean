module

public import QS.Lib.ParticularAlgNear
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.Ring

/-! A differential quotient by one parameter inside a valuation ring.
The quotient only needs to be a commutative algebra. In particular
no reducedness or separability assumption on a special fibre enters. -/

@[expose] public section

namespace QS.ParticularAlg.EndPoint

noncomputable section

variable {E : Type} [Field E] [Algebra ℂ E] {A : Subalgebra ℂ E} {V : ValuationSubring E}
  {D : E → E} {c : E}

def Stable (A : Subalgebra ℂ E) (D : E → E) :=
  ∀ a ∈ A, D a ∈ A

structure Laws (D : E → E) : Prop where
  add : ∀ a b, D (a+b) = D a + D b
  mul : ∀ a b, D (a*b) = a*D b + b*D a
  scalar : ∀ a, D (algebraMap ℂ E a) = 0
  one : D 1 = 0

theorem laws (D : Derivation ℂ Germ Germ) : Laws D :=
  ⟨map_add D, D.leibniz, D.map_algebraMap, D.map_one_eq_zero⟩

def restrict (l : Laws D) (h : Stable A D) : Derivation ℂ A A where
  toFun x := ⟨D x.val,h _ x.property⟩
  map_add' x y := Subtype.ext (l.add _ _)
  map_smul' r x := by
    apply Subtype.ext
    rw [Algebra.smul_def, Algebra.smul_def, RingHom.id_apply]
    change D (algebraMap ℂ E r * x.val) = algebraMap ℂ E r * D x.val
    rw [l.mul, l.scalar, mul_zero, add_zero]
  map_one_eq_zero' := Subtype.ext l.one
  leibniz' x y := Subtype.ext (l.mul _ _)

structure Collapse (A : Subalgebra ℂ E) (V : ValuationSubring E)
    (D : E → E) (R : Type) [CommRing R] [Algebra ℂ R] where
  proj : A →ₐ[ℂ] R
  δ : Derivation ℂ R R
  stable : Stable A D
  comm : ∀ x, δ (proj x) = proj ⟨D x.val, stable _ x.property⟩
  small : ∀ x : A, proj x = 0 → V.valuation x.val < 1
  bound : ∀ x ∈ A, V.valuation x ≤ 1

variable {R : Type} [CommRing R] [Algebra ℂ R] {q : Collapse A V D R}
  {x y : E} {a b : R}

def Image (q : Collapse A V D R) (x : E) (a : R) : Prop :=
  ∃ hx : x ∈ A, q.proj ⟨x,hx⟩ = a

theorem collapse (l : Laws D) (h : Stable A D) (hb : ∀ x ∈ A, V.valuation x ≤ 1)
    (hc : c ∈ A) (hn : V.valuation c < 1) (hd : ∃ t ∈ A, D c = c*t) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra ℂ R)
      (q : Collapse A V D R), Image q c 0 := by
  let C : A := ⟨c,hc⟩
  let I := Ideal.span ({C} : Set A)
  let π := Ideal.Quotient.mkₐ ℂ (A := ↥A) I
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hz (x : A) : π x = 0 ↔ C ∣ x := by
    change Ideal.Quotient.mk I x = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  have hC : π C = 0 := (hz _).mpr dvd_rfl
  have he (x : A) (hx : π x = 0) : π (restrict l h x) = 0 := by
    obtain ⟨a,rfl⟩ := (hz x).mp hx
    obtain ⟨t,ht,he⟩ := hd
    have hh : restrict l h C = C * ⟨t,ht⟩ := Subtype.ext he
    rw [(restrict l h).leibniz, hh, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
      map_mul, hC, zero_mul, zero_mul, mul_zero, zero_add]
  let L := Derivation.liftOfSurjective hπ he
  have hl (x : A) : L (π x) = π (restrict l h x) := Derivation.liftOfSurjective_apply hπ he _
  have hs (x : A) (hx : π x = 0) : V.valuation x.val < 1 := by
    obtain ⟨a,rfl⟩ := (hz x).mp hx
    change V.valuation (c*a.val) < 1
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (hb _ a.property)).trans_lt hn
  exact ⟨A ⧸ I, inferInstance, inferInstance, ⟨π,L,h,hl,hs,hb⟩, hc, hC⟩

namespace Image

theorem unique (hx : Image q x a) (hy : Image q x b) : a = b :=
  (Exists.choose_spec hx).symm.trans (Exists.choose_spec hy)

theorem mem (hx : Image q x a) : x ∈ A := Exists.choose hx

theorem bound (hx : Image q x a) : V.valuation x ≤ 1 := q.bound _ hx.mem

theorem small (hx : Image q x a) (ha : a = 0) : V.valuation x < 1 :=
  q.small _ ((Exists.choose_spec hx).trans ha)

theorem diff (hx : Image q x a) : Image q (D x) (q.δ a) := by
  obtain ⟨h,rfl⟩ := hx
  exact ⟨q.stable x h, (q.comm ⟨x,h⟩).symm⟩

theorem scalar (q : Collapse A V D R) (z : ℂ) : Image q (algebraMap ℂ E z) (algebraMap ℂ R z) :=
  ⟨A.algebraMap_mem _, q.proj.commutes z⟩

theorem zero (q : Collapse A V D R) : Image q 0 0 := ⟨zero_mem _,map_zero q.proj⟩

theorem one (q : Collapse A V D R) : Image q 1 1 := ⟨one_mem _,map_one q.proj⟩

theorem int (q : Collapse A V D R) (n : ℤ) : Image q (n:E) (n:R) := by
  simpa only [map_intCast] using scalar q (n:ℂ)

theorem num (q : Collapse A V D R) (n : ℕ) [n.AtLeastTwo] : Image q (OfNat.ofNat n) (OfNat.ofNat n) :=
  by simpa only [map_ofNat] using scalar q (OfNat.ofNat n)

theorem add (hx : Image q x a) (hy : Image q y b) : Image q (x+y) (a+b) := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact ⟨add_mem h k,map_add q.proj ⟨x,h⟩ ⟨y,k⟩⟩

theorem neg (hx : Image q x a) : Image q (-x) (-a) := by
  obtain ⟨h,rfl⟩ := hx
  exact ⟨neg_mem h,map_neg q.proj ⟨x,h⟩⟩

theorem sub (hx : Image q x a) (hy : Image q y b) : Image q (x-y) (a-b) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hx.add hy.neg

theorem mul (hx : Image q x a) (hy : Image q y b) : Image q (x*y) (a*b) := by
  obtain ⟨h,rfl⟩ := hx
  obtain ⟨k,rfl⟩ := hy
  exact ⟨mul_mem h k,map_mul q.proj ⟨x,h⟩ ⟨y,k⟩⟩

theorem pow (hx : Image q x a) (n : ℕ) : Image q (x^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hx

theorem near {A : Subalgebra ℂ Germ} {V : ValuationSubring Germ}
    {D : Germ → Germ} {q : Collapse A V D R} {x y : Germ} (hx : Image q x a) (hy : Image q y b) (he : a = b) :
    Near V.valuation x y := ⟨hx.bound,(hx.sub hy).small (sub_eq_zero.mpr he)⟩

theorem transfer (hx : Image q x a) (hy : Image q y b) (he : x = y) : a = b := by
  subst y
  exact hx.unique hy

theorem unit (hx : Image q x a) (hn : x ≠ 0) (hi : x⁻¹ ∈ A) : IsUnit a := by
  have hg : Image q x⁻¹ (q.proj ⟨x⁻¹,hi⟩) := ⟨hi,rfl⟩
  exact IsUnit.of_mul_eq_one _ ((hx.mul hg).transfer (one q) (mul_inv_cancel₀ hn))

end Image

end

end QS.ParticularAlg.EndPoint
