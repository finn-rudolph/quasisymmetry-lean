module

public import QS.Lib.IndependentClockExclusionTaylor2
import Mathlib.Tactic.Ring

/-! Three packed coefficient polynomials and their truncated arithmetic.
All terms, including substitutions, are computed by the kernel from
the preexisting four jet rows. -/

@[expose] public section

namespace QS.ClockExclusion

open ActiveClock MomentField Parameter Packed Cert

noncomputable section

structure Triple where
  a : Packed
  b : Packed
  d : Packed

namespace Triple

def empty := Packed.raw []
def fixed (p : Packed) : Triple := ⟨p,empty,empty⟩
def int (n : ℤ) := fixed (Packed.const n)
def z : Triple := ⟨empty,Packed.const 1,empty⟩
def add (p q : Triple) : Triple :=
  ⟨plus p.a q.a,plus p.b q.b,plus p.d q.d⟩
def mul (p q : Triple) : Triple :=
  ⟨times p.a q.a,plus (times p.a q.b) (times p.b q.a),
    plus (plus (times p.a q.d) (times p.b q.b)) (times p.d q.a)⟩
def pow (p : Triple) : ℕ → Triple
  | 0 => int 1
  | n+1 => mul (pow p n) p
def ok (p : Triple) := p.a.ok && p.b.ok && p.d.ok

variable {u : Site} {t : Parameter u} {x y : Ser} {v : ℕ → Ser} {p q : Triple}

def Valid (t : Parameter u) (v : ℕ → Ser) (x : Ser) (p : Triple) :=
  p.ok = true → t.Fits x (val v p.a) (val v p.b) (val v p.d)

theorem empty_val (v : ℕ → Ser) : val v empty = 0 := eval_nil _

theorem base (t : Parameter u) {r : Packed} (h : r.Gives v x) (hm : x ∈ u.F) :
    Valid t v x (fixed r) := by
  intro hok
  simp only [ok,fixed,Bool.and_eq_true] at hok
  simp only [fixed,h hok.1.1,empty_val]
  exact Fits.const t hm

theorem integer (t : Parameter u) (v : ℕ → Ser) (n : ℤ) : Valid t v n (int n) :=
  base t (num v n) (intCast_mem _ n)

theorem uniform (t : Parameter u) (v : ℕ → Ser) : Valid t v t.z z := by
  intro _
  simp only [z,empty_val,num v 1 rfl,Int.cast_one]
  exact Fits.variable_z t

theorem add_ok (h : (p.add q).ok = true) : p.ok = true ∧ q.ok = true := by
  simp only [ok,add,plus,Bool.and_eq_true] at *
  exact ⟨⟨⟨h.1.1.1,h.1.2.1⟩,h.2.1⟩,⟨⟨h.1.1.2,h.1.2.2⟩,h.2.2⟩⟩

theorem mul_ok (h : (p.mul q).ok = true) : p.ok = true ∧ q.ok = true := by
  simp only [ok,mul,plus,times,Bool.and_eq_true] at *
  exact ⟨⟨⟨h.1.1.1.1,h.1.2.2.1.1⟩,h.2.2.1.1⟩,
    ⟨⟨h.1.1.1.2,h.1.2.1.1.2⟩,h.2.1.1.1.2⟩⟩

theorem Valid.add (hp : Valid t v x p) (hq : Valid t v y q) : Valid t v (x+y) (p.add q) := by
  intro h
  obtain ⟨hl,hr⟩ := add_ok h
  simp only [ok,Triple.add,Bool.and_eq_true] at h
  unfold Triple.add
  change t.Fits _ (val v (plus _ _)) (val v (plus _ _)) (val v (plus _ _))
  have he (a b : Packed) (h : (plus a b).ok = true) :
      val v (plus a b) = val v a+val v b := Gives.add (fun _ => rfl) (fun _ => rfl) h
  rw [he _ _ h.1.1,he _ _ h.1.2,he _ _ h.2]
  exact (hp hl).add (hq hr)

theorem Valid.mul (hp : Valid t v x p) (hq : Valid t v y q) : Valid t v (x*y) (p.mul q) := by
  intro h
  obtain ⟨hl,hr⟩ := mul_ok h
  have he (a : Packed) : Gives v a (val v a) := fun _ => rfl
  simp only [ok,Triple.mul,Bool.and_eq_true] at h
  unfold Triple.mul
  rw [(he p.a).mul (he q.a) h.1.1,((he p.a).mul (he q.b)).add ((he p.b).mul (he q.a)) h.1.2,
    (((he p.a).mul (he q.d)).add ((he p.b).mul (he q.b))).add ((he p.d).mul (he q.a)) h.2]
  exact (hp hl).mul (hq hr)

theorem Valid.pow (hp : Valid t v x p) (n : ℕ) : Valid t v (x^n) (p.pow n) := by
  induction n with
  | zero => simpa only [Triple.pow,pow_zero,Int.cast_one] using integer t v 1
  | succ n ih =>
    rw [Triple.pow,pow_succ]
    exact ih.mul hp

end Triple
end
end QS.ClockExclusion
