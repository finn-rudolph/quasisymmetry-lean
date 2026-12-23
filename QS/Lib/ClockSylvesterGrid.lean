module

public import QS.Lib.ClockSylvesterChecks
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-! Interpolation over the residue field and the meaning of successful
list computations, including the final coprimality test. -/

@[expose] public section
namespace QS.ClockProfile.Modular
open Polynomial

variable {p m n t : ℕ}

theorem confirms_sound [Fact p.Prime] {claim : ℕ} {run : Option (ℕ × ℕ)} {z : ZMod p}
    (h : confirms p claim run = true)
    (inv : ∀ F V, run = some (F,V) → z * F = V) : z = claim := by
  obtain _ | ⟨F,V⟩ := run
  · contradiction
  have he := inv F V rfl
  simp only [confirms, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    Nat.beq_eq] at h
  have hf : (F : ZMod p) ≠ 0 := by
    intro e
    apply h.1
    rw [← ZMod.val_natCast, e, ZMod.val_zero, Nat.beq_refl]
  apply mul_right_cancel₀ hf
  rw [he, ← Nat.cast_mul, ← ZMod.natCast_mod V p, h.2, ZMod.natCast_mod]

theorem horner_eq (x : ℕ) (l : List ℕ) (a : ℕ) :
    (horner p x l a : ZMod p) = (a : ZMod p)*(x : ZMod p)^l.length + (descending p l).eval (x : ZMod p) := by
  induction l generalizing a with
  | nil => simp [horner, descending]
  | cons c l ih =>
    change ((forceN ((a*x+c)%p) (horner p x l) : ℕ) : ZMod p) = _
    rw [forceN_eq, ih]
    simp only [descending, List.length_cons, eval_add, eval_mul, eval_C,
      eval_pow, eval_X, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, pow_succ]
    ring

theorem value_eq (x : ℕ) (l : List ℕ) :
    (value p x l : ZMod p) = (descending p l).eval (x : ZMod p) := by
  simp [value,horner_eq]

theorem value_lt [Fact p.Prime] (x : ℕ) (l : List ℕ) : value p x l < p := by
  suffices ∀ a, a < p → horner p x l a < p from this 0 (Fact.out (p := p.Prime)).pos
  induction l with
  | nil => exact fun _ h => h
  | cons c l ih =>
    intro a _
    change forceN ((a*x+c)%p) (horner p x l) < p
    rw [forceN_eq]
    exact ih _ (Nat.mod_lt _ (Fact.out (p := p.Prime)).pos)

/-- Interpret a table in W with polynomial coefficients in D. -/
noncomputable def biv (p : ℕ) : Table → (ZMod p)[X][X]
  | [] => 0
  | row :: A => C (descending p row) * X^A.length + biv p A

theorem specialize_eq (x : ℕ) (A : Table) :
    descending p (specialize p x A) = (biv p A).map (evalRingHom (x : ZMod p)) := by
  induction A with
  | nil => simp [specialize,biv,descending]
  | cons r A ih =>
    simp only [specialize,List.map_cons,descending,List.length_map,biv,Polynomial.map_add,
      Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,coe_evalRingHom,value_eq] at *
    rw [ih]

theorem biv_coeff (A : Table) (ha : ∀ row ∈ A, row.length ≤ t+1) (j : ℕ) :
    ((biv p A).coeff j).natDegree ≤ t := by
  induction A with
  | nil => simp [biv]
  | cons r A ih =>
    rw [biv,coeff_add,coeff_C_mul_X_pow]
    apply (natDegree_add_le _ _).trans
    refine max_le ?_ (ih (fun l hl => ha l (List.mem_cons_of_mem _ hl)))
    split
    · exact descending_natDegree_le _ _ (ha r (by simp))
    · simp

theorem through {f : ℕ → Bool} (h : allThrough n f = true) (i : ℕ) (hi : i ≤ n) :
    f i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- The first n+1 residues are distinct even at the largest grid used. -/
theorem interpolate [Fact p.Prime] (hp : n < p) (f g : (ZMod p)[X])
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (he : ∀ i : ℕ, i ≤ n → f.eval (i : ZMod p) = g.eval (i : ZMod p)) : f = g := by
  apply eq_of_natDegree_lt_card_of_eval_eq f g (f := fun i : Fin (n+1) => (i.val : ZMod p))
  · intro i j h
    apply Fin.ext
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast_of_lt (by omega : i.val < p),
      ZMod.val_natCast_of_lt (by omega : j.val < p)] at this
  · exact fun i => he i.val (by omega)
  · rw [Fintype.card_fin]
    omega

theorem eliminate_sound [Fact p.Prime] (f g : List ℕ)
    (hf : f.length = m+1) (hg : g.length = n+1)
    (bf : ∀ v ∈ f, v < p) (bg : ∀ v ∈ g, v < p) (F V : ℕ)
    (hr : eliminate p m n f g = some (F,V)) :
    (descending p f).resultant (descending p g) m n * F = V :=
  resLoop_sound (Fact.out (p := p.Prime)).pos _ _ _ _ _ hf hg bf bg 1 1 F V _ (by simp) hr

/-- A nonzero value of the last resultant gives a Bézout identity
in the residue field without storing either multiplier. -/
theorem coprime_sound [Fact p.Prime] (P Q : List ℕ) (hp : P.length = 1249) (hq : 0 < Q.length)
    (h : coprime p P Q = true) : IsCoprime (descending p P) (descending p Q) := by
  simp only [coprime, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨bp,bq⟩, hr⟩ := h
  cases he : eliminate p (P.length-1) (Q.length-1) P Q with
  | none => simp [he] at hr
  | some fv =>
    obtain ⟨F,V⟩ := fv
    simp only [he, Bool.not_eq_true', Bool.eq_false_iff] at hr
    have hv := eliminate_sound P Q (by omega) (by omega) bp bq F V he
    let r := (descending p P).resultant (descending p Q) (P.length-1) (Q.length-1)
    have hn : r ≠ 0 := by
      intro hz
      change r * (F : ZMod p) = V at hv
      rw [hz, zero_mul] at hv
      apply hr
      rw [← ZMod.val_natCast, ← hv, ZMod.val_zero, Nat.beq_refl]
    obtain ⟨u,v,_,_,hu⟩ := exists_mul_add_mul_eq_C_resultant (descending p P) (descending p Q)
      (descending_natDegree_le p P (d := P.length-1) (by omega))
      (descending_natDegree_le p Q (d := Q.length-1) (by omega)) (.inl (by omega))
    refine ⟨C r⁻¹ * u, C r⁻¹ * v, ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, mul_comm u, mul_comm v, hu, ← map_mul,
      inv_mul_cancel₀ hn, map_one]

end QS.ClockProfile.Modular
