module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.RingTheory.Ideal.Basic
import Mathlib.Tactic.Ring

/-! Differential closure of a condition in two directions. For the value
test at a moving point we need the following elementary fact. The largest
differential ideal inside a radical ideal in characteristic zero is radical.
An element with one derivative regular modulo the value ideal is regular
modulo the differential ideal. -/

@[expose] public section

namespace QS.Meridian.High

variable {A : Type} [CommRing A]

structure Directions (A : Type) [CommRing A] where
  d : Bool → A →+ A
  prod : ∀ i x y, d i (x*y) = d i x*y + x*d i y

namespace Directions

variable (D : Directions A)

def word (w : List Bool) (x : A) := w.foldl (fun u i => D.d i u) x
def Core (P : A → Prop) (x : A) : Prop := ∀ w, P (D.word w x)

variable {D} {x y : A} {P Q : A → Prop}

theorem Core.val (h : D.Core P x) : P x := h []

theorem Core.step (h : D.Core P x) (i : Bool) : D.Core P (D.d i x) :=
  fun w => h (i::w)

theorem coinduct (S : A → Prop) (hs : ∀ x, S x → P x)
    (hd : ∀ i x, S x → S (D.d i x)) (hx : S x) : D.Core P x := by
  intro w
  induction w generalizing x with
  | nil => exact hs x hx
  | cons i _ ih => exact ih (hd i x hx)

theorem Core.mono (hx : D.Core P x) (h : ∀ x, P x → Q x) : D.Core Q x :=
  fun _ => h _ (hx _)

theorem word_zero (D : Directions A) (w) : D.word w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => change D.word w (D.d i 0) = _; rwa [map_zero]

theorem word_add (D : Directions A) (w) (x y : A) :
    D.word w (x+y) = D.word w x + D.word w y := by
  induction w generalizing x y with
  | nil => rfl
  | cons i w ih =>
    change D.word w (D.d i (x+y)) = _
    rw [map_add,ih]
    rfl

theorem word_neg (D : Directions A) (w) (x : A) :
    D.word w (-x) = -D.word w x := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change D.word w (D.d i (-x)) = _
    rw [map_neg,ih]
    rfl

theorem Core.add (hx : D.Core P x) (hy : D.Core P y)
    (ha : ∀ {x y}, P x → P y → P (x+y)) : D.Core P (x+y) := by
  intro w; rw [word_add]; exact ha (hx w) (hy w)

theorem Core.mul (hx : D.Core Q x) (hy : D.Core P y)
    (ha : ∀ {x y}, P x → P y → P (x+y))
    (hm : ∀ {x y}, Q x → P y → P (x*y)) : D.Core P (x*y) := by
  intro w
  induction w generalizing x y with
  | nil => exact hm hx.val hy.val
  | cons i w ih =>
    change P (D.word w (D.d i (x*y)))
    rw [D.prod,word_add]
    exact ha (ih (hx.step i) hy) (ih hx (hy.step i))

theorem Core.neg (hx : D.Core P x) (hn : ∀ {x}, P x → P (-x)) : D.Core P (-x) := by
  intro w; rw [word_neg]; exact hn (hx w)

theorem d_one (D : Directions A) (i) : D.d i 1 = 0 := by
  have h := D.prod i 1 1
  simp only [mul_one,one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem core_const (h : ∀ i, D.d i x = 0) (h₀ : P 0) (hx : P x) :
    D.Core P x := by
  rintro (_ | ⟨i,w⟩)
  · exact hx
  · change P (D.word w (D.d i x))
    rwa [h,word_zero]

def ring (D : Directions A) (C : Subring A) : Subring A where
  carrier := {x | D.Core (· ∈ C) x}
  zero_mem' := fun w => by rw [D.word_zero]; exact C.zero_mem
  one_mem' := core_const D.d_one C.zero_mem C.one_mem
  add_mem' := fun h k => Core.add h k C.add_mem
  neg_mem' := fun h => Core.neg h C.neg_mem
  mul_mem' := fun h k => Core.mul h k C.add_mem C.mul_mem

def ideal (D : Directions A) (I : Ideal A) : Ideal A where
  carrier := {x | D.Core (· ∈ I) x}
  zero_mem' := fun w => by rw [D.word_zero]; exact I.zero_mem
  add_mem' := fun h k => Core.add h k I.add_mem
  smul_mem' c x hx := Core.mul (Q := fun _ => True) (x := c) (fun _ => trivial) hx
    I.add_mem (fun {_ _} _ h => I.mul_mem_left _ h)

theorem d_mem {I : Ideal A} (i) (hx : x ∈ D.ideal I) : D.d i x ∈ D.ideal I :=
  Core.step hx i

theorem mem {I : Ideal A} (hx : x ∈ D.ideal I) : x ∈ I := Core.val hx

theorem pow (D : Directions A) (i) (x : A) (n : ℕ) :
    D.d i (x^(n+1)) = (n+1:A)*x^n*D.d i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),D.prod,ih,pow_succ x n]
    push_cast
    ring

theorem word_nat_mul (D : Directions A) (w) (x : A) (n : ℕ) :
    D.word w ((n:A)*x) = (n:A)*D.word w x := by
  simp only [← nsmul_eq_mul]
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    change D.word w (D.d i (n • x)) = _
    rw [map_nsmul,ih]
    rfl

variable {I : Ideal A}

/-- The only characteristic-zero input. -/
def TorsionFree (I : Ideal A) : Prop := ∀ n : ℕ, n ≠ 0 → ∀ x : A, (n:A)*x ∈ I → x ∈ I

theorem nat_cancel (hc : TorsionFree I) (n : ℕ) (hn : n ≠ 0)
    (h : (n:A)*x ∈ D.ideal I) : x ∈ D.ideal I := by
  intro w
  exact hc n hn _ (by rw [← word_nat_mul]; exact h w)

private theorem reduce_power (i) (n : ℕ) (hc : TorsionFree I) (h : x^(n+1)*y ∈ D.ideal I) :
    x^n * (D.d i x * y^2) ∈ D.ideal I := by
  have hd := D.d_mem i h
  rw [D.prod,D.pow] at hd
  apply nat_cancel hc (n+1) (Nat.succ_ne_zero _)
  convert (D.ideal I).sub_mem ((D.ideal I).mul_mem_left y hd)
    ((D.ideal I).mul_mem_left (D.d i y) h) using 1
  push_cast
  ring

private theorem nil_step (i) (hc : TorsionFree I) (n m : ℕ)
    (h : x^n * D.d i x ^ m ∈ D.ideal I) : ∃ k, (D.d i x)^k ∈ D.ideal I := by
  induction n generalizing m with
  | zero => exact ⟨m,by simpa using h⟩
  | succ n ih =>
    have hd := reduce_power i n hc h
    rw [← pow_mul,← pow_succ'] at hd
    exact ih _ hd

theorem radical (hc : TorsionFree I) (hr : ∀ {x : A} (n : ℕ), x^n ∈ I → x ∈ I)
    (n : ℕ) (h : x^n ∈ D.ideal I) : x ∈ D.ideal I := by
  refine coinduct (D := D) (P := (· ∈ I)) (fun x => ∃ n : ℕ, x^n ∈ D.ideal I)
    ?_ ?_ (x := x) ⟨n,h⟩
  · rintro y ⟨m,hm⟩
    exact hr m (mem hm)
  · rintro i y ⟨m,hm⟩
    exact nil_step i hc m 0 (by simpa using hm)

theorem strip (h : x*y ∈ D.ideal I) (i) :
    D.d i x*y^2 ∈ D.ideal I := by
  have hd := D.d_mem i h
  rw [D.prod] at hd
  convert (D.ideal I).sub_mem ((D.ideal I).mul_mem_left y hd)
    ((D.ideal I).mul_mem_left (D.d i y) h) using 1
  ring

theorem nonflat (hc : TorsionFree I) (hr : ∀ {x : A} (n : ℕ), x^n ∈ I → x ∈ I)
    (hx : ∃ w, ∀ v, D.word w x*v ∈ I → v ∈ I)
    (h : x*y ∈ D.ideal I) : y ∈ D.ideal I := by
  obtain ⟨w,hw⟩ := hx
  induction w generalizing x y with
  | cons i w ih =>
    exact D.radical hc hr 2 (ih (x := D.d i x) (D.strip h i) hw)
  | nil =>
    refine coinduct (D := D) (P := (· ∈ I))
      (fun u => ∃ a, (∀ v, a*v ∈ I → v ∈ I) ∧ a*u ∈ D.ideal I) ?_ ?_ (x := y) ⟨x,hw,h⟩
    · rintro u ⟨b,hb,hu⟩
      exact hb u (mem hu)
    · rintro i u ⟨b,hb,hu⟩
      refine ⟨b*b,fun v h' => hb v (hb _ (by rwa [← mul_assoc])),?_⟩
      rw [mul_comm]
      simpa only [sq] using D.strip (x := u) (y := b) (by rwa [mul_comm]) i (I := I)

end Directions
end QS.Meridian.High
