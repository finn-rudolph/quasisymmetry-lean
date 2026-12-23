module

public import QS.Lib.IndependentClockExpansionExtend
import Mathlib.FieldTheory.Perfect
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transport a derivation by testing generators. The discrepancy is
a derivation along the expansion map. It vanishes on the parameter,
so it can be extended by clearing powers of the parameter. Separability
then makes it zero, without differentiating the normalizing root. -/

@[expose] public section

namespace QS.ClockExclusion.Expansion

open ActiveClock MomentField Polynomial IntermediateField

noncomputable section

variable {A R : Type} [CommRing A] [CommRing R] {φ : A →+* R} {d : A → R}

structure Rule (φ : A →+* R) (d : A → R) : Prop where
  add : ∀ x y, d (x+y) = d x+d y
  mul : ∀ x y, d (x*y) = d x*φ y+φ x*d y

abbrev Diff (D : R → R) := Rule (RingHom.id R) D

namespace Rule

theorem zero (h : Rule φ d) : d 0 = 0 := by simpa using h.add 0 0
theorem one (h : Rule φ d) : d 1 = 0 := by simpa using h.mul 1 1

theorem pow (h : Rule φ d) (x : A) (n : ℕ) :
    d (x^(n+1)) = ((n:R)+1)*φ x^n*d x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,h.mul,ih,map_pow]
    push_cast
    ring

theorem vanishes (h : Rule φ d) {x : A} (hx : d x = 0) (n : ℕ) : d (x^n) = 0 := by
  cases n with
  | zero => rw [pow_zero,h.one]
  | succ n => rw [h.pow,hx,mul_zero]

variable {K L : Type} [Field K] [Field L] {f : K →+* L} {D : K → L}

theorem inv (h : Rule f D) {x : K} (hx : D x = 0) : D x⁻¹ = 0 := by
  by_cases hn : x = 0
  · rw [hn,inv_zero,h.zero]
  have he := h.mul x x⁻¹
  rw [mul_inv_cancel₀ hn,h.one,hx,zero_mul,zero_add] at he
  exact (mul_eq_zero.mp he.symm).resolve_left ((map_ne_zero f).mpr hn)

variable [Algebra ℝ K]

def kernel (h : Rule f D) (hc : ∀ x, D (algebraMap ℝ K x) = 0) : IntermediateField ℝ K where
  carrier := {x | D x = 0}
  zero_mem' := h.zero
  one_mem' := h.one
  add_mem' {x y} hx hy := (h.add x y).trans (by rw [show D x = 0 from hx,show D y = 0 from hy,zero_add])
  mul_mem' {x y} hx hy := (h.mul x y).trans (by rw [show D x = 0 from hx,show D y = 0 from hy,
    zero_mul,mul_zero,zero_add])
  algebraMap_mem' := hc
  inv_mem' := fun _ hx => h.inv hx

theorem algebraic [CharZero K] (h : Rule f D) {B : IntermediateField ℝ K}
    (hb : ∀ b ∈ B, D b = 0) (x : K) (hx : IsAlgebraic B x) : D x = 0 := by
  have he (p : B[X]) : D (aeval x p) = f (aeval x (derivative p))*D x := by
    induction p using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add,h.add,ha,hb,map_add,map_add,map_add,add_mul]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial,derivative_mul,derivative_C,zero_mul,zero_add,map_mul,map_mul,
        aeval_C,map_pow,aeval_X,h.mul,IntermediateField.algebraMap_apply,hb _ a.2,zero_mul,zero_add,map_mul]
      cases n with
      | zero => simp [h.one]
      | succ n =>
        rw [h.pow,derivative_X_pow,map_mul,aeval_C,map_pow,aeval_X,map_mul,map_pow]
        simp only [Nat.succ_sub_one,map_add,map_one,map_natCast,Nat.cast_succ,mul_assoc]
  have hs := PerfectField.separable_of_irreducible (minpoly.irreducible hx.isIntegral)
  have hn := hs.aeval_derivative_ne_zero (minpoly.aeval B x)
  exact (mul_eq_zero.mp (show f (aeval x (derivative (minpoly B x)))*D x = 0 by
    rw [← he,minpoly.aeval,h.zero])).resolve_left ((map_ne_zero f).mpr hn)

end Rule

theorem extend_rule {K : Type} [Field K] {o : K → ℚ} (v : IsOrder o)
    (t : Disk v) (ht : (t:K) ≠ 0) (ho : o t = 1)
    [IsDomain R] (φ : Disk v →+* R) (hne : φ t ≠ 0)
    (d : Disk v → R) (h : Rule φ d) (hd : d t = 0) :
    ∃ (f : K →+* FractionRing R) (D : K → FractionRing R), Rule f D ∧
      ∀ x : Disk v, D x = 0 ↔ d x = 0 := by
  let i := algebraMap R (FractionRing R)
  have hi : Function.Injective i := IsFractionRing.injective R (FractionRing R)
  let g := i.comp φ
  have hg : Function.Injective g := hi.comp (injective v t ht ho φ hne)
  let f := IsFractionRing.lift (K := K) hg
  have hf (a : Disk v) : f a = i (φ a) := IsFractionRing.lift_algebraMap hg a
  have aux (x : K) : ∃ (a b : Disk v), (a:K) = x*b ∧ (b:K) ≠ 0 ∧ d b = 0 := by
    obtain ⟨n,hn⟩ := exists_nat_gt (-o x)
    have ht' : OrdGe o (x*(t:K)^n) 0 :=
      (v.ge_mul (OrdGe.of_eq rfl) (OrdGe.of_eq (v.pow ht n))).mono (by rw [ho]; linarith)
    exact ⟨⟨_,v.mem_valuationSubring.mpr ht'⟩,t^n,rfl,pow_ne_zero _ ht,h.vanishes hd n⟩
  choose a b hab using aux
  let D (x : K) := i (d (a x)) / f (b x)
  have lift (x : K) (u w : Disk v) (hu : (u:K) = x*w) (hw : (w:K) ≠ 0) (hdw : d w = 0) :
      D x * f w = i (d u) := by
    have hh : a x*w = u*b x := Subtype.ext (show (a x:K)*(w:K) = (u:K)*b x by
      rw [(hab x).1,hu]; ring)
    have hv := congrArg d hh
    rw [h.mul,h.mul,hdw,(hab x).2.2,mul_zero,mul_zero,add_zero,add_zero] at hv
    have hn := (map_ne_zero f).mpr (hab x).2.1
    unfold D
    rw [div_mul_eq_mul_div,div_eq_iff hn,hf,hf,← map_mul,← map_mul,hv]
  refine ⟨f,D,⟨?_,?_⟩,?_⟩
  · intro x y
    have hn := mul_ne_zero (hab x).2.1 (hab y).2.1
    have hd' : d (b x*b y) = 0 := by rw [h.mul,(hab x).2.2,(hab y).2.2]; ring
    have hu : ((a x*b y+a y*b x : Disk v):K) = (x+y)*((b x*b y : Disk v):K) := by
      change (a x:K)*b y + (a y:K)*b x = (x+y)*((b x:K)*b y)
      rw [(hab x).1,(hab y).1]; ring
    apply mul_right_cancel₀ ((map_ne_zero f).mpr hn)
    have hh := lift (x+y) (a x*b y+a y*b x) (b x*b y) hu hn hd'
    rw [show ((b x*b y : Disk v):K) = (b x:K)*b y from rfl] at hh
    rw [hh,h.add,h.mul,h.mul,(hab x).2.2,(hab y).2.2,map_mul,
      add_mul,← mul_assoc, lift _ _ _ (hab x).1 (hab x).2.1 (hab x).2.2,
      mul_comm (f (b x)) (f (b y)),← mul_assoc, lift _ _ _ (hab y).1 (hab y).2.1 (hab y).2.2]
    simp only [hf,map_add,map_mul,mul_zero,add_zero]
  · intro x y
    have hn := mul_ne_zero (hab x).2.1 (hab y).2.1
    have hd' : d (b x*b y) = 0 := by rw [h.mul,(hab x).2.2,(hab y).2.2]; ring
    have hu : ((a x*a y : Disk v):K) = (x*y)*((b x*b y : Disk v):K) := by
      change (a x:K)*a y = (x*y)*((b x:K)*b y)
      rw [(hab x).1,(hab y).1]; ring
    apply mul_right_cancel₀ ((map_ne_zero f).mpr hn)
    have hh := lift (x*y) (a x*a y) (b x*b y) hu hn hd'
    rw [show ((b x*b y : Disk v):K) = (b x:K)*b y from rfl] at hh
    rw [hh,h.mul,map_add,map_mul,map_mul,← hf,← hf,
      (hab x).1,(hab y).1,map_mul,map_mul,map_mul,
      ← lift _ _ _ (hab x).1 (hab x).2.1 (hab x).2.2,
      ← lift _ _ _ (hab y).1 (hab y).2.1 (hab y).2.2]
    ring
  · intro x
    have he := lift x x 1 (mul_one _).symm one_ne_zero h.one
    change D x*f 1 = _ at he
    rw [map_one,mul_one] at he
    rw [he,map_eq_zero_iff i hi]

end
end QS.ClockExclusion.Expansion
