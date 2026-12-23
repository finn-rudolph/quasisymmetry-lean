module

public import QS.Lib.ActiveClockFieldRewrite
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Triangular elimination without solved coefficient tables

Use a relation c · x = b by first multiplying the whole test by c,
then replacing c · x. This is safe even if no term can be replaced.
New relations come from the already vanishing rows. For example, to
eliminate the first speed coefficient, multiply the first Q₂ equation
by i/n and read off its linear coefficient. We do not need to predict
that coefficient, or assume anything about the degree of the equation.
The test succeeds only if the resulting polynomial vanishes identically.
-/

@[expose] public section

namespace QS.ClockCurve.Curve.Divergent.Eliminate

open ActiveClock Packed Cert

noncomputable section

/-- Repeated application also handles powers of the variable. -/
structure Pass where
  rule : Rule
  count : ℕ

def Valid (X : ℕ → ℂ) (rs : List Pass) := ∀ r ∈ rs, r.rule.Holds X

/-- Discard a zero pivot. Only nonzero integer multipliers are used. -/
def applyRule (p : Packed) (r : Rule) :=
  if r.c = 0 then p else (times (const r.c) p).rewriteBy r

def many (r : Rule) (p : Packed) : ℕ → Packed
  | 0 => p
  | i+1 => applyRule (many r p i) r

def reduce (rs : List Pass) (p : Packed) : Packed :=
  rs.foldl (fun q s => many s.rule q s.count) p

/-- The selected coefficient is merely a suggested pivot. -/
def linear (i : ℕ) (p : Packed) : ℤ :=
  (p.terms.find? fun a => Nat.beq a.2 (256^i)).elim 0 Prod.fst

def solve (i : ℕ) (p : Packed) : Rule :=
  let a := linear i p
  ⟨a,[i],Packed.plus (times (const a) (v i)) (Packed.neg p)⟩

/-- The row is multiplied by a monomial so that the planned pivot
is an integer after applying the previous substitutions. -/
structure Step where
  index : ℕ
  count : ℕ
  factor : Packed
  eqn : Packed

/-- Clear common integer factors when adding an equation to the triangular
system. The equality check includes all the original arithmetic guards. -/
def primitive (p : Packed) : Packed :=
  let g := p.terms.foldl (fun g a => Nat.gcd g a.1.natAbs) 0
  let q := raw (p.terms.map fun a => (a.1 / (g:ℤ), a.2))
  if g ≠ 0 ∧ check (times (const g) q) p = true then q else p

def push (post rs : List Pass) (s : Step) :=
  rs ++ [⟨solve s.index (primitive (reduce (rs ++ post) (times s.factor s.eqn))), s.count⟩]

def derive (post rs : List Pass) (ss : List Step) := ss.foldl (push post) rs

variable {X : ℕ → ℂ} {rs : List Pass} {p : Packed} {a : ℂ}

theorem one {r : Rule} (hr : r.Holds X) (hp : Gives X p a) :
    ∃ b : ℂ, b ≠ 0 ∧ Gives X (applyRule p r) (b*a) := by
  unfold applyRule
  split
  · exact ⟨1,one_ne_zero,by rw [one_mul]; exact hp⟩
  next hn => exact ⟨r.c,Int.cast_ne_zero.mpr hn,((num X r.c).mul hp).rewriteBy hr⟩

theorem repeated {r : Rule} (hr : r.Holds X) (hp : Gives X p a) (k : ℕ) :
    ∃ b : ℂ, b ≠ 0 ∧ Gives X (many r p k) (b*a) := by
  induction k with
  | zero => exact ⟨1,one_ne_zero,by rw [one_mul]; exact hp⟩
  | succ k ih =>
    obtain ⟨b,hb,h⟩ := ih
    obtain ⟨e,he,h'⟩ := one hr h
    exact ⟨e*b,mul_ne_zero he hb,by rw [mul_assoc]; exact h'⟩

theorem reduce_sound (h : Valid X rs) (hp : Gives X p a) :
    ∃ b : ℂ, b ≠ 0 ∧ Gives X (reduce rs p) (b*a) := by
  induction rs generalizing p a with
  | nil => exact ⟨1,one_ne_zero,by rw [one_mul]; exact hp⟩
  | cons r rs ih =>
    obtain ⟨b,hb,hp'⟩ := repeated (h r List.mem_cons_self) hp r.count
    obtain ⟨e,he,he'⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) hp'
    exact ⟨e*b,mul_ne_zero he hb,by rw [mul_assoc]; exact he'⟩

theorem solved (hp : Gives X p 0) (i : ℕ) : (solve i p).Holds X := by
  have hh := ((num X (linear i p)).mul (var X i)).add hp.neg
  simpa only [Rule.Holds,solve,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,neg_zero,add_zero] using hh

theorem primitive_zero (hp : Gives X p 0) : Gives X (primitive p) 0 := by
  unfold primitive
  dsimp only
  split
  next h =>
    intro _
    have hv (q : Packed) : Gives X q (val X q) := fun _ => rfl
    have hh := ((num X _).mul (hv _)).checked hp h.2
    exact (mul_eq_zero.mp hh).resolve_left (by exact_mod_cast h.1)
  · exact hp

theorem append {post : List Pass} (h : Valid X rs) (ht : Valid X post) : Valid X (rs ++ post) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (h r) (ht r)

variable {post : List Pass}

theorem push_valid (ht : Valid X post) (h : Valid X rs) {s : Step} (he : Gives X s.eqn 0) :
    Valid X (push post rs s) := by
  have hf : Gives X s.factor (val X s.factor) := fun _ => rfl
  obtain ⟨b,_,h₀⟩ := reduce_sound (append h ht) (hf.mul he)
  rw [mul_zero,mul_zero] at h₀
  intro r hr
  rcases List.mem_append.mp hr with hr|hr
  · exact h r hr
  obtain rfl := List.mem_singleton.mp hr
  exact solved (primitive_zero h₀) _

theorem derive_valid (ht : Valid X post) (h : Valid X rs) {ss : List Step}
    (he : ∀ s ∈ ss, Gives X s.eqn 0) : Valid X (derive post rs ss) := by
  induction ss generalizing rs with
  | nil => exact h
  | cons s ss ih =>
    exact ih (push_valid ht h (he s List.mem_cons_self))
      (fun q hq => he q (List.mem_cons_of_mem _ hq))

theorem conclude (h : Valid X rs) (hp : Gives X p a)
    (hc : Packed.check (reduce rs p) (raw []) = true) : a = 0 := by
  obtain ⟨b,hb,hh⟩ := reduce_sound h hp
  have hz : Gives X (raw []) 0 := fun _ => eval_nil X
  exact (mul_eq_zero.mp (hh.checked hz hc)).resolve_left hb

end

end QS.ClockCurve.Curve.Divergent.Eliminate
