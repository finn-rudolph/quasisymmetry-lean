module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Spectral projection at a selected rate. A witness may contain
arbitrary other modes. Killing one of these by E−λ costs a factor m−λ
at the selected rate m. No degree bound on a common filter is needed. -/

@[expose] public section

namespace QS.LargeTilt

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {E : Derivation ℂ A A} {q : A →ₗ[ℂ] ℂ} {m a b : ℂ} {x y : A}

def jet (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (n : ℕ) :=
  q.comp (E.toLinearMap^n)

theorem jet_zero (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (x : A) :
    jet E q 0 x = q x := by rw [jet,pow_zero]; rfl

theorem jet_succ (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (n : ℕ) (x : A) :
    jet E q (n+1) x = jet E q n (E x) := by rw [jet,jet,pow_succ]; rfl

def Tone (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (x : A) (m a : ℂ) :=
  ∀ n : ℕ, jet E q n x = m^n*a

inductive Observe (E : Derivation ℂ A A) (q : A →ₗ[ℂ] ℂ) (m : ℂ) : A → ℂ → Prop
  | pure {x : A} {a : ℂ} : Tone E q x m a → Observe E q m x a
  | step {x : A} {a : ℂ} (r : ℂ) : m ≠ r →
      Observe E q m (E x-r • x) ((m-r)*a) → Observe E q m x a

namespace Tone

theorem zero : Tone E q 0 m 0 := by intro n; rw [map_zero,mul_zero]

theorem act (h : Tone E q x m a) : Tone E q (E x) m (m*a) := by
  intro n
  rw [← jet_succ,h _,pow_succ,mul_assoc]

theorem of_rate (hx : q x = a)
    (h : ∀ n, jet E q n (E x-m • x) = 0) : Tone E q x m a := by
  intro n
  induction n with
  | zero => rw [jet_zero,hx,pow_zero,one_mul]
  | succ n ih =>
    have hm := h n
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,ih] at hm
    rw [jet_succ,hm,pow_succ']; ring

theorem push (h : Tone E q x m a) (r : ℂ) :
    Tone E q (E x-r • x) m ((m-r)*a) := by
  intro n
  rw [map_sub,map_smul,smul_eq_mul,h.act _,h _]
  ring

theorem add (h : Tone E q x m a) (k : Tone E q y m b) : Tone E q (x+y) m (a+b) := by
  intro n; rw [map_add,h _,k _,mul_add]

theorem scale (h : Tone E q x m a) (c : ℂ) : Tone E q (c • x) m (c*a) := by
  intro n; rw [map_smul,smul_eq_mul,h _,mul_left_comm]

theorem vanish (h : Tone E q x m a) {r : ℂ} (e : r ≠ m) : Observe E q r x 0 := by
  apply Observe.step m e
  apply Observe.pure
  intro n
  rw [map_sub,map_smul,smul_eq_mul,h.act _,h _,mul_zero,mul_zero]
  ring

end Tone

namespace Observe

theorem zero : Observe E q m 0 0 := .pure .zero

theorem unique (h : Observe E q m x a) (hx : x = 0) : a = 0 := by
  induction h with
  | pure h => simpa [hx,jet_zero] using (h 0).symm
  | step r ne _ ih =>
    exact (mul_eq_zero.mp (ih (by simp [hx]))).resolve_left (sub_ne_zero.mpr ne)

theorem push (h : Observe E q m x a) (r : ℂ) :
    Observe E q m (E x-r • x) ((m-r)*a) := by
  induction h with
  | pure h => exact .pure (h.push r)
  | step s ne _ ih =>
    apply Observe.step s ne
    convert ih using 1
    · simp only [map_sub,E.map_smul]; module
    ring

theorem act (h : Observe E q m x a) : Observe E q m (E x) (m*a) := by
  simpa only [zero_smul,sub_zero] using h.push 0

theorem scale (h : Observe E q m x a) (c : ℂ) : Observe E q m (c • x) (c*a) := by
  induction h with
  | pure h => exact .pure (h.scale c)
  | step s ne _ ih =>
    apply Observe.step s ne
    convert ih using 1
    · rw [E.map_smul,smul_sub,smul_comm c s]
    ring

theorem add_tone (k : Observe E q m y b) (h : Tone E q x m a) :
    Observe E q m (x+y) (a+b) := by
  induction k generalizing x a with
  | pure k => exact .pure (h.add k)
  | step s ne _ ih =>
    apply Observe.step s ne
    rw [map_add,smul_add,add_sub_add_comm,mul_add]
    exact ih (h.push s)

theorem add (h : Observe E q m x a) (k : Observe E q m y b) :
    Observe E q m (x+y) (a+b) := by
  induction h generalizing y b with
  | pure h => exact k.add_tone h
  | step s ne _ ih =>
    apply Observe.step s ne
    rw [map_add,smul_add,add_sub_add_comm,mul_add]
    exact ih (k.push s)

theorem neg (h : Observe E q m x a) : Observe E q m (-x) (-a) :=
  by simpa using h.scale (-1)

theorem sub (h : Observe E q m x a) (k : Observe E q m y b) :
    Observe E q m (x-y) (a-b) :=
  by simpa only [sub_eq_add_neg] using h.add k.neg

theorem equal (h : Observe E q m x a) (k : Observe E q m y b) (e : x = y) : a = b :=
  sub_eq_zero.mp ((h.sub k).unique (sub_eq_zero.mpr e))

theorem scalar (h : Observe E q m x a) (c : ℂ) :
    Observe E q m (algebraMap ℂ A c*x) (c*a) := by rw [← Algebra.smul_def]; exact h.scale _

end Observe
end
end QS.LargeTilt
