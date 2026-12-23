module

public import QS.Proofs.FifthSparse
import QS.Lib.CertUnit
import Mathlib.Tactic.Ring

/-! Linear operations on homogeneous input tables. Group by the three geometric
indices v,k,b and use integer products only inside a single group. The tag is
a monomial in the profile chart, including the two shear coordinates. -/

@[expose] public section

namespace QS.Fifth.Affine

open Polynomial Cert QS.Products Arithmetic Sparse

noncomputable section

inductive Tag
  | one | omega | freq | I | j₂ | j₄

def Tag.code : Tag → ℕ
  | .one => 0
  | .omega => 256^2
  | .freq => 256^0 + 256^2
  | .I => 256^4
  | .j₂ => 256^10
  | .j₄ => 256^29

def Tag.val (y : ℕ → ℝ) : Tag → ℝ
  | .one => 1
  | .omega => y 2
  | .freq => y 0 * y 2
  | .I => y 4
  | .j₂ => y 10
  | .j₄ => y 29

theorem Tag.ok (y : ℕ → ℝ) (t : Tag) : Cert.mono y t.code = t.val y := by
  cases t <;> simp only [code, val, Cert.mono_zero, mono_unit]
  rw [mono_add_unit y (256^0) 2 (by decide), mono_unit]

structure Key where
  i : ℕ
  p : ℤ
  e : ℕ
  deriving DecidableEq

structure Term where
  key : Key
  c : ℤ
  tag : Tag
  f : Factor

def Term.scalar (y : ℕ → ℝ) (t : Term) : ℝ :=
  (t.c : ℝ) * t.tag.val y * t.f.atPoint y

def Term.pol (y : ℕ → ℝ) (k b : ℝ) (t : Term) : ℝ[X] :=
  monomial t.key.i (t.scalar y * k^t.key.p * b^t.key.e)

def total (y : ℕ → ℝ) (k b : ℝ) (ts : List Term) : ℝ[X] :=
  (ts.map (Term.pol y k b)).sum

def Term.ok (D : ℕ) (t : Term) : Bool :=
  D == (D/t.f.den)*t.f.den

def Term.line (D : ℕ) (t : Term) : List CPoly :=
  if t.c = 0 then [[]] else [[(((D/t.f.den : ℕ) : ℤ)*t.c, t.tag.code)], t.f.p]

def bucket (s : Key) (ts : List Term) : List Term :=
  ts.filter (fun t => decide (t.key = s))

def rest (s : Key) (ts : List Term) : List Term :=
  ts.filter (fun t => !decide (t.key = s))

def cancel (D : ℕ) (n : ℕ) : List Term → Bool :=
  Nat.rec (motive := fun _ => List Term → Bool) List.isEmpty
    (fun _ loop ts => match ts with
      | [] => true
      | t :: us =>
        let gs := bucket t.key (t::us)
        checkProducts (gs.map (Term.line D)) [] && loop (rest t.key (t::us))) n

def check (D : ℕ) (ts : List Term) : Bool :=
  !(D == 0) && ts.all (Term.ok D) && cancel D ts.length ts

variable (y : ℕ → ℝ) (k b : ℝ) {D : ℕ}

theorem Term.eval_line (t : Term) (hd : D ≠ 0) (ho : t.ok D = true) :
    ((t.line D).map (Cert.eval y)).prod = (D : ℝ) * t.scalar y := by
  by_cases hc : t.c = 0
  · simp [Term.line, Term.scalar, hc, Cert.eval_nil]
  have he : D = D / t.f.den * t.f.den := beq_iff_eq.mp ho
  have hn : (t.f.den : ℝ) ≠ 0 := by
    have H : t.f.den ≠ 0 := by
      intro h
      rw [h, mul_zero] at he
      exact hd he
    exact_mod_cast H
  have hd' : (D : ℝ) = ((D/t.f.den : ℕ) : ℝ) * t.f.den := by exact_mod_cast he
  simp only [Term.line, hc, ↓reduceIte, Term.scalar, Factor.atPoint, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, mul_one, Cert.eval_cons, Cert.eval_nil, add_zero, Tag.ok, Int.cast_mul,
    Int.cast_natCast]
  rw [hd']
  field_simp

theorem eq_total (s : Key) (ts : List Term) (hs : ∀ t ∈ ts, t.key = s) :
    total y k b ts =
      monomial s.i ((ts.map (Term.scalar y)).sum * k^s.p * b^s.e) := by
  unfold total
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))]
    simp only [Term.pol, hs t List.mem_cons_self, List.map_cons, List.sum_cons,
      add_mul, map_add]

theorem bucket_zero (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (s : Key) (ts : List Term) (hd : D ≠ 0) (ho : ∀ t ∈ ts, t.ok D = true)
    (hc : checkProducts ((bucket s ts).map (Term.line D)) [] = true) :
    total y k b (bucket s ts) = 0 := by
  have h := checkProducts_sound y _ _ hc h01 h23
  rw [List.map_map, Cert.eval_nil] at h
  have he :
      ((bucket s ts).map (fun t => ((t.line D).map (Cert.eval y)).prod)).sum =
      (D : ℝ) * ((bucket s ts).map (Term.scalar y)).sum := by
    have hb : ∀ t ∈ bucket s ts, t.ok D = true :=
      fun t ht => ho t (List.mem_filter.mp ht).1
    generalize bucket s ts = us at hb ⊢
    induction us with
    | nil => simp
    | cons t us ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, t.eval_line y hd (hb t List.mem_cons_self),
        ih (fun v hv => hb v (List.mem_cons_of_mem _ hv))]
  have hz : ((bucket s ts).map (Term.scalar y)).sum = 0 := by
    exact (mul_eq_zero.mp (he.symm.trans h)).resolve_left (by exact_mod_cast hd)
  rw [eq_total y k b s (bucket s ts) (fun t ht => of_decide_eq_true (List.mem_filter.mp ht).2), hz]
  simp

theorem split (s : Key) (ts : List Term) :
    total y k b ts = total y k b (bucket s ts) + total y k b (rest s ts) := by
  unfold total bucket rest
  induction ts with
  | nil => simp
  | cons t ts ih =>
    by_cases h : t.key = s <;> simp [h, ih, add_left_comm, add_assoc]

theorem cancel_ok (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1) (hd : D ≠ 0)
    (n : ℕ) (ts : List Term) (ho : ∀ t ∈ ts, t.ok D = true)
    (hc : cancel D n ts = true) : total y k b ts = 0 := by
  induction n generalizing ts with
  | zero =>
    cases ts with
    | nil => simp [total]
    | cons t ts => exact (Bool.false_ne_true hc).elim
  | succ n ih =>
    cases ts with
    | nil => simp [total]
    | cons t ts =>
      change checkProducts ((bucket t.key (t::ts)).map (Term.line D)) [] &&
        cancel D n (rest t.key (t::ts)) = true at hc
      rw [Bool.and_eq_true] at hc
      rw [split y k b t.key, bucket_zero y k b h01 h23 t.key _ hd ho hc.1, zero_add]
      exact ih _ (fun v hv => ho v (List.mem_filter.mp hv).1) hc.2

theorem check_ok (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1)
    (ts : List Term) (h : check D ts = true) : total y k b ts = 0 := by
  simp only [check, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.all_eq_true] at h
  exact cancel_ok y k b h01 h23 h.1.1 _ ts h.1.2 h.2

theorem total_append (ts us : List Term) :
    total y k b (ts ++ us) = total y k b ts + total y k b us := by
  simp [total]

def lift (ts : List Atom) (c : ℤ := 1) (tag : Tag := .one) (s : ℤ := 0) : List Term :=
  ts.map (fun t => ⟨⟨t.i,t.p+s,t.e⟩,c,tag,t.fac⟩)

theorem lift_ok (hk : k ≠ 0) (ts : List Atom) (c : ℤ) (tag : Tag) (s : ℤ) :
    total y k b (lift ts c tag s) = C ((c : ℝ) * tag.val y * k^s) * factor y k b ts := by
  unfold total lift factor
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, ih, Atom.value, Term.pol,
      Term.scalar, zpow_add₀ hk, C_mul_monomial]
    congr 2
    ring

def agrees (D : ℕ) (ts : List Atom) (us : List Term) : Bool :=
  check D (lift ts (-1) ++ us)

theorem agrees_ok (h01 : y 0 * y 1 = 1) (h23 : y 2 * y 3 = 1) (hk : k ≠ 0)
    {ts : List Atom} {us : List Term} (h : agrees D ts us = true) :
    factor y k b ts = total y k b us := by
  have he := check_ok y k b h01 h23 (lift ts (-1) ++ us) h
  rw [total_append, lift_ok y k b hk] at he
  simp [Tag.val] at he
  rw [add_comm, ← sub_eq_add_neg] at he
  exact (sub_eq_zero.mp he).symm

end

end QS.Fifth.Affine
