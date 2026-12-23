module

public import QS.Proofs.AlgFastBranchWeights
public import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.Tactic.Ring

/-! The degree-zero field as a subfield of a branch fraction field.
The logarithmic derivation is defined on all homogeneous fractions.
Only fractions with denominator a power of the parameter need be
locally nilpotent. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

noncomputable section

variable {A K : Type} [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K]

structure Component (A K : Type) [CommRing A] [Algebra ℂ A] [Field K] [Algebra ℂ K] where
  D : Derivation ℂ A A
  σ : A →ₐ[ℂ] K
  stable : ∀ a, σ a = 0 → σ (D a) = 0
  z : A
  regular : σ z ≠ 0
  first : D z = z

namespace Component

variable (b : Component A K) {x y u v : K} {a c : A} {i : ℕ}

def Ratio (x : K) : Prop :=
  ∃ (i : ℕ) (a c : A), Weight b.D i a ∧ Weight b.D i c ∧ b.σ c ≠ 0 ∧ b.σ a = x * b.σ c

theorem ratio_scalar (k : ℂ) : b.Ratio (algebraMap ℂ K k) :=
  ⟨0,algebraMap ℂ A k,1, by rw [Nat.cast_zero]; exact .scalar _ _,
    .eigen (by simp), by simp, by simp⟩

def field : IntermediateField ℂ K where
  carrier := {x | b.Ratio x}
  zero_mem' := by change b.Ratio 0; simpa only [map_zero] using b.ratio_scalar 0
  one_mem' := by change b.Ratio 1; simpa only [map_one] using b.ratio_scalar 1
  algebraMap_mem' := b.ratio_scalar
  add_mem' := by
    rintro x y ⟨i,a,c,ha,hc,hc₀,hx⟩ ⟨j,d,e,hd,he,he₀,hy⟩
    refine ⟨i+j,a*e+c*d,c*e,?_,?_,?_,?_⟩
    · rw [Nat.cast_add]; exact (ha.mul he).add (hc.mul hd)
    · rw [Nat.cast_add]; exact hc.mul he
    · rw [map_mul]; exact mul_ne_zero hc₀ he₀
    rw [map_add, map_mul, map_mul, map_mul, hx, hy]
    ring
  mul_mem' := by
    rintro x y ⟨i,a,c,ha,hc,hc₀,hx⟩ ⟨j,d,e,hd,he,he₀,hy⟩
    refine ⟨i+j,a*d,c*e,?_,?_,?_,?_⟩
    · rw [Nat.cast_add]; exact ha.mul hd
    · rw [Nat.cast_add]; exact hc.mul he
    · rw [map_mul]; exact mul_ne_zero hc₀ he₀
    rw [map_mul, map_mul, hx, hy, mul_mul_mul_comm]
  inv_mem' := by
    rintro x ⟨i,a,c,ha,hc,hc₀,hx⟩
    by_cases h : x = 0
    · subst x
      change b.Ratio (0:K)⁻¹; simpa only [inv_zero, map_zero] using b.ratio_scalar 0
    exact ⟨i,c,a,hc,ha,by rw [hx]; exact mul_ne_zero h hc₀,
      by rw [hx,inv_mul_cancel_left₀ h]⟩

theorem ratio_mem (ha : Weight b.D i a) (hc : Weight b.D i c) (h : b.σ c ≠ 0) :
    b.σ a / b.σ c ∈ b.field :=
  ⟨i,a,c,ha,hc,h,(div_mul_cancel₀ _ h).symm⟩

def Slope (x u : K) : Prop :=
  ∃ a c : A, b.σ c ≠ 0 ∧ b.σ a = x * b.σ c ∧
    b.σ (b.D a) = u * b.σ c + x * b.σ (b.D c)

theorem prod (a c : A) : b.σ (b.D (a*c)) = b.σ a*b.σ (b.D c) + b.σ c*b.σ (b.D a) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem exists_slope (x : b.field) : ∃ u : b.field, b.Slope x u := by
  obtain ⟨i,a,c,ha,hc,hn,he⟩ := (show b.Ratio x from x.property)
  refine ⟨⟨_,sub_mem (b.ratio_mem ha.diff hc hn)
    (mul_mem x.property (b.ratio_mem hc.diff hc hn))⟩,a,c,hn,he,?_⟩
  change _ = (b.σ (b.D a) / b.σ c - (x:K) * (b.σ (b.D c) / b.σ c)) * b.σ c + _
  rw [sub_mul, mul_assoc _ (_/_), div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn, sub_add_cancel]

variable {b}

theorem Slope.unique (h : b.Slope x u) (h' : b.Slope x v) : u = v := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  have hs := b.stable (a*e-c*d) (by rw [map_sub,map_mul,map_mul,ha,hd]; ring)
  rw [map_sub,map_sub,b.prod,b.prod,ha,hd,hu,hv] at hs
  apply mul_right_cancel₀ (mul_ne_zero hc he)
  apply sub_eq_zero.mp
  convert hs using 1
  ring

theorem Slope.add (h : b.Slope x u) (h' : b.Slope y v) : b.Slope (x+y) (u+v) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  refine ⟨a*e+c*d,c*e,by rw [map_mul]; exact mul_ne_zero hc he,?_,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,ha,hd]
    ring
  rw [map_add,map_add,b.prod,b.prod,b.prod,map_mul,ha,hd,hu,hv]
  ring

theorem Slope.mul (h : b.Slope x u) (h' : b.Slope y v) :
    b.Slope (x*y) (x*v+y*u) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  obtain ⟨d,e,he,hd,hv⟩ := h'
  refine ⟨a*d,c*e,by rw [map_mul]; exact mul_ne_zero hc he,?_,?_⟩
  · rw [map_mul,map_mul,ha,hd,mul_mul_mul_comm]
  rw [b.prod,b.prod,map_mul,ha,hd,hu,hv]
  ring

theorem Slope.smul (h : b.Slope x u) (k : ℂ) : b.Slope (k • x) (k • u) := by
  obtain ⟨a,c,hc,ha,hu⟩ := h
  refine ⟨k • a,c,hc,?_,?_⟩
  · rw [map_smul,ha,smul_mul_assoc]
  rw [Derivation.map_smul,map_smul,hu,smul_add,smul_mul_assoc,smul_mul_assoc]

variable (b)

def L : Derivation ℂ b.field b.field :=
  Derivation.mk' {
    toFun x := (b.exists_slope x).choose
    map_add' := fun x y => Subtype.ext ((b.exists_slope (x+y)).choose_spec.unique
      ((b.exists_slope x).choose_spec.add (b.exists_slope y).choose_spec))
    map_smul' := fun k x => Subtype.ext ((b.exists_slope (k • x)).choose_spec.unique
      ((b.exists_slope x).choose_spec.smul k))
  } (fun x y => Subtype.ext ((b.exists_slope (x*y)).choose_spec.unique
      ((b.exists_slope x).choose_spec.mul (b.exists_slope y).choose_spec)))

theorem slope (x : b.field) : b.Slope x (b.L x) := (b.exists_slope x).choose_spec

theorem zpow (n : ℕ) : b.D (b.z^n) = (n:ℂ) • b.z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Derivation.leibniz,b.first,ih,Nat.cast_succ,add_smul,one_smul,
      smul_eq_mul,smul_eq_mul,mul_smul_comm,mul_comm b.z,add_comm]

def norm (a : A) (h : Weight b.D i a) : b.field :=
  ⟨_,b.ratio_mem h (.eigen (b.zpow i)) (by rw [map_pow]; exact pow_ne_zero _ b.regular)⟩

theorem coe_norm (h : Weight b.D i a) : (b.norm a h : K) = b.σ a / b.σ b.z^i := by
  change b.σ a / b.σ (b.z ^ i) = _
  rw [map_pow]

theorem norm_spec (h : Weight b.D i a) : b.σ a = (b.norm a h : K) * b.σ (b.z^i) :=
  (div_mul_cancel₀ _ (by rw [map_pow]; exact pow_ne_zero _ b.regular)).symm

theorem norm_down (h : Weight b.D i a) :
    b.L (b.norm a h) = b.norm _ h.down := by
  apply Subtype.ext
  apply (b.slope _).unique
  refine ⟨a,b.z^i,by rw [map_pow]; exact pow_ne_zero _ b.regular,b.norm_spec h,?_⟩
  rw [← b.norm_spec h.down, b.zpow,lower_apply, map_sub, map_smul, map_smul, mul_smul_comm,
    ← b.norm_spec h, sub_add_cancel]

theorem nil (h : Weight b.D i a) : ∃ m : ℕ, b.L^[m] (b.norm a h) = 0 := by
  obtain ⟨m,hm⟩ := weight_iff.mp h
  refine ⟨m,?_⟩
  induction m generalizing a with
  | zero =>
    apply Subtype.ext
    change (b.norm a h : K) = 0
    rw [coe_norm,show a = 0 from hm,map_zero,zero_div]
  | succ m ih =>
    rw [Function.iterate_succ_apply, norm_down]
    exact ih h.down (by rwa [← Function.iterate_succ_apply])

end Component

end

end QS.ParticularAlg.Fast.Branch
