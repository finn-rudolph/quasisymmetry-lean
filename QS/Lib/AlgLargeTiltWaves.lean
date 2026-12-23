module

public import QS.Lib.AlgLargeTiltInitial
public import QS.Lib.AlgLargeTiltObserve
public import QS.Lib.AlgLargeTiltPair
import Mathlib.Tactic.Ring

/-! Initial coefficients of a product multiply. If the time dependence
of the initials has nonnegative integral rates, encode their sum by a
polynomial in a formal exponential. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {I : Ideal A} {χ : A →ₐ[ℂ] ℂ} {E : Derivation ℂ A A}
  {x y : A} {a b : ℂ} {i j k l : ℕ} {p r : ℂ[X]}

structure Probe (I : Ideal A) (χ : A →ₐ[ℂ] ℂ) (E : Derivation ℂ A A) extends Initial I χ where
  center : I ≤ RingHom.ker χ
  stable : ∀ x ∈ I, E x ∈ I

namespace Probe

variable (g : Probe I χ E)

abbrev read (n : ℕ) (m : ℂ) := Observe E (g.q n) m

include g in
theorem power (hx : x ∈ I^i) : E x ∈ I^i := by
  induction i generalizing x with
  | zero => rw [pow_zero,Ideal.one_eq_top]; trivial
  | succ n ih =>
    rw [pow_succ] at hx ⊢
    change x ∈ I^n • I at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul,E.leibniz,smul_eq_mul,smul_eq_mul,mul_comm b]
      exact add_mem (Ideal.mul_mem_mul ha (g.stable _ hb)) (Ideal.mul_mem_mul (ih ha) hb)
    intro a b ha hb; rw [map_add]; exact add_mem ha hb

theorem scalar (hx : x ∈ I^i) (y : A) : g.q i (y*x) = χ y*g.q i x := by
  have v := g.mul (i := 0) (x := y) (by rw [pow_zero,Ideal.one_eq_top]; trivial) hx
  rwa [zero_add,g.ground] at v

theorem vanish (hx : x ∈ I^(i+1)) : g.q i x = 0 := by
  rw [pow_succ'] at hx
  change x ∈ I • I^i at hx
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [smul_eq_mul,g.scalar hb,show χ a = 0 from g.center ha,zero_mul]
  intro a b ha hb; rw [map_add,ha,hb,zero_add]

theorem killed {J : Ideal A} (stable : ∀ x ∈ J, E x ∈ J) (zero : ∀ x ∈ J, g.q i x = 0)
    (hx : x ∈ J) (n : ℕ) : jet E (g.q i) n x = 0 := by
  induction n generalizing x with
  | zero => rw [jet_zero]; exact zero _ hx
  | succ n ih => rw [jet_succ]; exact ih (stable _ hx)

theorem higher (hx : x ∈ I^(i+1)) (n : ℕ) : jet E (g.q i) n x = 0 :=
  g.killed (fun _ => g.power) (fun _ => g.vanish) hx n

theorem product (hx : x ∈ I^i) (hy : y ∈ I^j)
    {r s : ℂ} (ha : Tone E (g.q i) x r a) (hb : Tone E (g.q j) y s b) :
    Tone E (g.q (i+j)) (x*y) (r+s) (a*b) := by
  intro n
  induction n generalizing x y a b with
  | zero =>
    have u := ha 0
    have v := hb 0
    simp only [jet_zero,pow_zero,one_mul] at u v
    rw [jet_zero,g.mul hx hy,u,v,pow_zero,one_mul]
  | succ n ih =>
    rw [jet_succ,E.leibniz,smul_eq_mul,smul_eq_mul,mul_comm y,map_add,
      ih hx (g.power hy) ha hb.act,ih (g.power hx) hy ha.act hb,pow_succ]
    ring

inductive Waves (i : ℕ) : A → ℂ[X] → Prop
  | atom {x : A} (hx : x ∈ I^i) (k : ℕ) (a : ℂ)
      (h : Tone E (g.q i) x k a) : Waves i x (C a * X^k)
  | add {x y : A} {p r : ℂ[X]} : Waves i x p → Waves i y r → Waves i (x+y) (p+r)
  | scale {x : A} {p : ℂ[X]} (a : ℂ) : Waves i x p → Waves i (a • x) (C a*p)

namespace Waves

variable {g}

theorem mem (h : g.Waves i x p) : x ∈ I^i := by
  induction h with
  | atom hx => exact hx
  | add _ _ u v => exact add_mem u v
  | scale a _ u => rw [Algebra.smul_def]; exact Ideal.mul_mem_left _ _ u

theorem silent (hx : x ∈ I^i) (h : ∀ n, jet E (g.q i) n x = 0) : g.Waves i x 0 := by
  simpa using (atom (g := g) hx 0 0 (by intro n; rw [h,mul_zero]))

theorem high (hx : x ∈ I^(i+1)) : g.Waves i x 0 :=
  silent (Ideal.pow_le_pow_right (Nat.le_succ i) hx) (g.higher hx)

theorem zero : g.Waves i 0 0 := high (zero_mem _)

theorem neg (h : g.Waves i x p) : g.Waves i (-x) (-p) := by simpa using h.scale (-1)

theorem sub (h : g.Waves i x p) (e : g.Waves i y r) : g.Waves i (x-y) (p-r) :=
  by simpa only [sub_eq_add_neg] using h.add e.neg

theorem scalar (h : g.Waves i x p) (a : ℂ) :
    g.Waves i (algebraMap ℂ A a*x) (C a*p) := by rw [← Algebra.smul_def]; exact h.scale _

theorem mul_atom (h : g.Waves i x p) (hy : y ∈ I^j) (k : ℕ) (a : ℂ)
    (e : Tone E (g.q j) y k a) : g.Waves (i+j) (x*y) (p*(C a*X^k)) := by
  induction h with
  | @atom x hx l b hb =>
    have u := g.product hx hy hb e
    rw [← Nat.cast_add] at u
    have z := atom (g := g) (show x*y ∈ I^(i+j) by
      rw [pow_add]; exact Ideal.mul_mem_mul hx hy) (l+k) (b*a) u
    rw [map_mul,pow_add,mul_mul_mul_comm] at z
    exact z
  | add _ _ u v => rw [add_mul,add_mul]; exact u.add v
  | scale b _ u => rw [smul_mul_assoc,mul_assoc]; exact u.scale b

theorem mul (h : g.Waves i x p) (e : g.Waves j y r) : g.Waves (i+j) (x*y) (p*r) := by
  induction e with
  | atom hy k a u => exact h.mul_atom hy k a u
  | add _ _ u v => rw [mul_add,mul_add]; exact u.add v
  | scale b _ u => rw [mul_smul_comm,mul_left_comm]; exact u.scale b

theorem observe (h : g.Waves i x p) (k : ℕ) :
    g.read i (k:ℂ) x (p.coeff k) := by
  induction h with
  | atom hx n a e =>
    rw [coeff_C_mul_X_pow]
    by_cases v : n = k
    · subst k; rw [if_pos rfl]; exact Observe.pure e
    rw [if_neg (Ne.symm v)]
    exact e.vanish (by exact_mod_cast Ne.symm v)
  | add _ _ u v => rw [coeff_add]; exact Observe.add u v
  | scale a _ u => rw [coeff_C_mul]; exact Observe.scale u a

end Waves

def Band (n k : ℕ) (x : A) (a : ℂ) :=
  ∃ p : ℂ[X], g.Waves n x p ∧ Lead p k a

namespace Band

variable {g}

theorem read (h : g.Band i k x a) : g.read i k x a := by
  obtain ⟨p,hp,e⟩ := h
  rw [← e.2]
  exact hp.observe k

theorem add (h : g.Band i k x a) (e : g.Band i k y b) : g.Band i k (x+y) (a+b) := by
  obtain ⟨p,hp,u⟩ := h
  obtain ⟨q,hq,v⟩ := e
  exact ⟨_,hp.add hq,u.add v⟩

theorem mul (h : g.Band i k x a) (e : g.Band j l y b) :
    g.Band (i+j) (k+l) (x*y) (a*b) := by
  obtain ⟨p,hp,u⟩ := h
  obtain ⟨q,hq,v⟩ := e
  exact ⟨_,hp.mul hq,u.mul v⟩

theorem scale (h : g.Band i k x a) (c : ℂ) :
    g.Band i k (c • x) (c*a) := by
  obtain ⟨p,hp,u⟩ := h
  have q : Lead (C c) 0 c := by simp [Lead]
  exact ⟨_,hp.scale c,by simpa using q.mul u⟩

theorem neg (h : g.Band i k x a) : g.Band i k (-x) (-a) :=
  by simpa using h.scale (-1)

theorem sub (h : g.Band i k x a) (e : g.Band i k y b) : g.Band i k (x-y) (a-b) :=
  by simpa only [sub_eq_add_neg] using h.add e.neg

theorem silent (h : g.Waves i x 0) : g.Band i k x 0 :=
  ⟨0,h,by simp [Lead]⟩

end Band
end Probe
end
end QS.LargeTilt
