module

public import QS.Lib.AlgIsolatedChart
public import QS.Lib.TaylorFieldLaurent
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Initial series for the isolated spin chart. Divide the i-th
derivative by t r^(n+i) *after* differentiation. Thus t and r are
external scales. In particular neither is differentiated. -/

@[expose] public section

namespace QS.Spin

open MomentField RankTransverse.V IsLocalRing PowerSeries

noncomputable section

variable {F : Type} [Field F] [Algebra ℝ F]
  {w : Chart F} {f g r t : F} {n m : ℕ}

abbrev Chart.Res (w : Chart F) := ResidueField w.v.W

structure Value (w : Chart F) (f : F) (a : w.Res) : Prop where
  mem : f ∈ w.v.W
  eq : residue w.v.W ⟨f,mem⟩ = a

namespace Value
variable {a b : w.Res}

theorem unique (h : Value w f a) (k : Value w f b) : a = b := h.eq.symm.trans k.eq

theorem add (h : Value w f a) (k : Value w g b) : Value w (f+g) (a+b) :=
  ⟨add_mem h.mem k.mem, (map_add (residue w.v.W) ⟨f,h.mem⟩ ⟨g,k.mem⟩).trans (congrArg₂ (·+·) h.eq k.eq)⟩

theorem mul (h : Value w f a) (k : Value w g b) : Value w (f*g) (a*b) :=
  ⟨mul_mem h.mem k.mem, (map_mul (residue w.v.W) ⟨f,h.mem⟩ ⟨g,k.mem⟩).trans (congrArg₂ (·*·) h.eq k.eq)⟩

theorem neg (h : Value w f a) : Value w (-f) (-a) :=
  ⟨neg_mem h.mem,(map_neg (residue w.v.W) ⟨f,h.mem⟩).trans (congrArg Neg.neg h.eq)⟩

theorem num (k : ℕ) [k.AtLeastTwo] : Value w (OfNat.ofNat k) (OfNat.ofNat k) :=
  ⟨ofNat_mem _ k,by
    rw [← map_ofNat (residue w.v.W)]
    congr 1⟩

theorem one : Value w 1 1 := ⟨one_mem _,map_one _⟩

theorem zero : Value w 0 0 := ⟨zero_mem _,map_zero _⟩

variable [CharZero F]
theorem small (h : Higher w.o f 0) : Value w f 0 := ⟨w.v.integral h.ge,w.v.red_pos h⟩

theorem ne (h : Value w f a) (hn : f ≠ 0) (ho : w.o f = 0) : a ≠ 0 := by
  rw [← h.eq]; exact w.v.red_unit hn ho

end Value

/-- All leading coefficients, represented by exponential generating
series. The factor t permits a separate second comparison. -/
def Lead (w : Chart F) (r t : F) (n : ℕ) (f : F) (y : w.Res⟦X⟧) : Prop :=
  ∀ i : ℕ, Value w (w.D^[i] f / (t*r^(n+i))) (constantCoeff (derivative^[i] y))

namespace Lead

variable {a b : w.Res⟦X⟧}

theorem diff (h : Lead w r t n f a) :
    Lead w r t (n+1) (w.D f) (derivative a) := by
  intro i
  rw [Nat.add_right_comm,Nat.add_assoc]
  simpa only [Function.iterate_succ_apply] using h (i+1)

theorem eq [CharZero F] (h : Lead w r t n f a) (k : Lead w r t n g b) (e : f = g) : a = b := by
  subst g
  let := w.v.char
  ext i
  have he := (h i).unique (k i)
  rw [constantCoeff_iterate_derivative,constantCoeff_iterate_derivative] at he
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)) he

theorem zero : Lead w r t n 0 0 := by
  intro i
  have he : w.D^[i] 0 = 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [Function.iterate_succ_apply',ih,w.d.zero]
  rw [he,zero_div,iterate_derivative_zero,map_zero]
  exact Value.zero

theorem add (h : Lead w r t n f a) (k : Lead w r t n g b) :
    Lead w r t n (f+g) (a+b) := by
  intro i
  induction i generalizing n f g a b with
  | zero =>
    simp only [Function.iterate_zero_apply,map_add,add_div]; exact (h 0).add (k 0)
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,w.d.add,map_add,
      ← Nat.add_assoc,Nat.add_right_comm]
    exact ih h.diff k.diff

theorem neg (h : Lead w r t n f a) : Lead w r t n (-f) (-a) := by
  intro i
  induction i generalizing n f a with
  | zero =>
    simp only [Function.iterate_zero_apply,map_neg,neg_div]; exact (h 0).neg
  | succ i ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,w.d.neg,map_neg,
      ← Nat.add_assoc,Nat.add_right_comm]
    exact ih h.diff

theorem sub (h : Lead w r t n f a) (k : Lead w r t n g b) :
    Lead w r t n (f-g) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg]; exact h.add k.neg

private theorem sumPow {S : Type} [Add S] (D : S → S) (p : ∀ x y, D (x+y) = D x+D y)
    (i : ℕ) (x y : S) : D^[i] (x+y) = D^[i] x+D^[i] y := by
  induction i with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      Function.iterate_succ_apply',ih,p]

theorem mul (h : Lead w r 1 n f a) (k : Lead w r t m g b) :
    Lead w r t (n+m) (f*g) (a*b) := by
  intro i
  induction i generalizing n m f g a b with
  | zero =>
    simp only [Function.iterate_zero_apply,map_mul,Nat.add_zero]
    have q := (h 0).mul (k 0)
    rw [div_mul_div_comm,one_mul,mul_left_comm (r^_),← pow_add] at q
    exact q
  | succ i ih =>
    have q := ih h.diff k
    have e := ih h k.diff
    rw [show n+1+m+i=n+m+(i+1) by omega] at q
    rw [show n+(m+1)+i=n+m+(i+1) by omega] at e
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,w.d.mul,
      Derivation.leibniz,smul_eq_mul,smul_eq_mul,
      show a*derivative b+b*derivative a=derivative a*b+a*derivative b by ring,
      sumPow _ w.d.add,sumPow _ (map_add derivative),map_add,add_div]
    exact q.add e

theorem times (h : Lead w r t n f a) (k : Lead w r 1 m g b) :
    Lead w r t (n+m) (f*g) (a*b) := by
  rw [mul_comm,mul_comm a,Nat.add_comm]
  exact k.mul h

theorem num (j : ℕ) [j.AtLeastTwo] :
    Lead w r 1 0 (OfNat.ofNat j) (OfNat.ofNat j) := by
  intro i
  cases i with
  | zero =>
    simp only [Function.iterate_zero_apply,map_ofNat,Nat.add_zero,pow_zero,one_mul,div_one]
    exact Value.num (w := w) j
  | succ i =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,w.d.ofNat,
      show derivative (OfNat.ofNat j:w.Res⟦X⟧) = 0 by rw [← map_ofNat C j,derivative_C]]
    simpa only [zero_add,Nat.add_comm 1] using zero (w := w) (r := r) (t := 1) (n := 1) i

theorem sq (h : Lead w r 1 n f a) : Lead w r 1 (n+n) (f^2) (a^2) := by
  rw [pow_two,pow_two]; exact h.mul h

theorem cancel (h : Lead w r t n (f-g) 0) (k : Lead w r t n g b) : Lead w r t n f b := by
  simpa only [sub_add_cancel,zero_add] using h.add k

theorem off [CharZero F] (h : Lead w r t n f a) (k : Lead w r t n (f-g) 0)
    (l : Lead w r t n g b) : a = b :=
  h.eq (k.cancel l) rfl

theorem nz [CharZero F] (h : Lead w r t n f a) (hf : f ≠ 0) (ht : t*r^n ≠ 0)
    (ho : w.o f = w.o (t*r^n)) : a ≠ 0 := by
  intro he
  have q := h 0
  rw [he,Function.iterate_zero_apply,Function.iterate_zero_apply,map_zero,Nat.add_zero] at q
  exact q.ne (div_ne_zero hf ht) (by rw [w.v.div hf ht,ho,sub_self]) rfl

theorem exists_of [CharZero F] (ht : t ≠ 0) (hr : r ≠ 0)
    (hf : ∀ i : ℕ, OrdGe w.o (w.D^[i] f) (w.o t+(n+i:ℕ)*w.o r)) :
    ∃ a, Lead w r t n f a := by
  let := w.v.char
  have reg (i : ℕ) : w.D^[i] f / (t*r^(n+i)) ∈ w.v.W := by
    apply w.v.integral
    apply (w.v.ge_div (hf i) (mul_ne_zero ht (pow_ne_zero _ hr))).mono
    rw [w.v.mul _ _ ht (pow_ne_zero _ hr),w.v.pow hr,sub_self]
  refine ⟨PowerSeries.mk (fun i => residue w.v.W ⟨_,reg i⟩ / (i.factorial:w.Res)),?_⟩
  intro i
  rw [constantCoeff_iterate_derivative,coeff_mk,mul_div_cancel₀ _
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i))]
  exact ⟨reg i,rfl⟩

/-- Move a whole fourth-order comparison to the second scale.
Only the constant coefficient changes the scale. -/
theorem move (h : Lead w r 1 (4+n) f a) (hr : r ≠ 0) (ht : t ≠ 0)
    {c : w.Res} (e : Value w (r^4/t) c) : Lead w r t n f (C c*a) := by
  intro i
  have he : derivative^[i] (C c*a) = C c*derivative^[i] a := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,Derivation.leibniz,
        derivative_C,smul_zero,add_zero,smul_eq_mul]
  rw [he,map_mul,constantCoeff_C]
  have z := e.mul (h i)
  rw [show r^4/t*(w.D^[i] f/(1*r^(4+n+i))) = w.D^[i] f/(t*r^(n+i)) by
    rw [Nat.add_assoc,pow_add r 4]; field_simp] at z
  exact z

end Lead
end
end QS.Spin
