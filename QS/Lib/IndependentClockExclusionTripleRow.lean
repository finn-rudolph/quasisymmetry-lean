module

public import QS.Lib.IndependentClockExclusionTriple
import Mathlib.Tactic.Ring

/-! Evaluate the three leading weights of an input row on the
three coefficients of each normalized jet. -/

@[expose] public section

namespace QS.ClockExclusion.Triple

open ActiveClock MomentField Parameter Edge PressurePlace.Face Cert Packed

noncomputable section

def total (l : List Triple) : Triple :=
  ⟨collect (l.map Triple.a),collect (l.map Triple.b),collect (l.map Triple.d)⟩

def monoAt (f : ℕ → Triple) (m : ℕ) : ℕ → Triple
  | 0 => int 1
  | n+1 => if digit m n = 0 then monoAt f m n
    else mul (monoAt f m n) ((f n).pow (digit m n))

def term (f : ℕ → Triple) (d : ℤ) (e : ℤ × ℕ) :=
  mul (mul (int e.1) (monoAt f e.2 39)) (z.pow (d-deg point.w e.2).toNat)

def row (f : ℕ → Triple) (d : ℤ) (p : CPoly) := total (p.map (term f d))

def high (d : ℤ) (m : ℕ) := decide (d-2 ≤ deg point.w m)

def take (f : ℕ → Triple) (d : ℤ) (p : CPoly) := row f d (splitBy (high d) p)

def small_codes (p : CPoly) := p.all fun e => decide (e.2 < 256^39)

variable {u : Site} {t : Parameter u} {v : ℕ → Ser} {f : ℕ → Triple} {p : CPoly} {d : ℤ}

theorem collect_cons (l : List Packed) (a : Packed) (h : (collect (a::l)).ok = true) :
    val v (collect (a::l)) = val v a + val v (collect l) := by
  have hh : (collect l).ok = true := (Bool.and_eq_true_iff.mp h).2
  rw [collect_val h,collect_val hh,List.map_cons,List.sum_cons]

theorem valid_cons {l : List Triple} {x y : Ser} {r : Triple}
    (hx : Valid t v x r) (hy : Valid t v y (total l)) : Valid t v (x+y) (total (r::l)) := by
  intro h
  simp only [ok,total,List.map_cons,Bool.and_eq_true] at h
  have he : (r.add (total l)).ok = true := by
    simpa only [ok,add,total,plus,collect,List.all_cons,List.map_cons,Bool.and_eq_true] using h
  have hh := hx.add hy he
  simp only [total,List.map_cons,collect_cons _ _ h.1.1,collect_cons _ _ h.1.2,collect_cons _ _ h.2]
  simpa only [add,val,plus,eval_addP,total] using hh

def Slots (t : Parameter u) (v : ℕ → Ser) (f : ℕ → Triple) :=
  ∀ n, n < 39 → Valid t v (u.jets n*t.z^point.w n) (f n)

theorem Slots.mono (h : Slots t v f) {m : ℕ} (hm : m < 256^39) :
    Valid t v (Cert.mono u.jets m*t.z^deg point.w m) (monoAt f m 39) := by
  have aux (n : ℕ) (hn : n ≤ 39) :
      Valid t v ((∏ i ∈ Finset.range n, u.jets i ^ digit m i)*t.z^(degN point.w m n))
        (monoAt f m n) := by
    induction n with
    | zero => simpa [degN,monoAt] using integer t v 1
    | succ n ih =>
      rw [monoAt,Finset.prod_range_succ,degN]
      split
      next he =>
        simpa only [he,pow_zero,mul_one,Nat.cast_zero,mul_zero,add_zero] using ih (by omega)
      rw [zpow_add₀ t.nz,zpow_mul,zpow_natCast]
      convert (ih (by omega)).mul ((h n hn).pow (digit m n)) using 1
      ring
  have hw (i : ℕ) (hi : 19 ≤ i) : point.w i = 0 := by
    unfold Vertex.w Weight.curvature Weight.rate Weight.spin
    split_ifs <;> omega
  have he : Cert.mono u.jets m = ∏ i ∈ Finset.range 39, u.jets i^digit m i := by
    rw [mono_eq_prod _ (le_max_left m 39)]
    symm
    apply Finset.prod_subset (Finset.range_subset_range.mpr (le_max_right m 39))
    intro i _ hi
    have hh : m < 256 ^ i := hm.trans_le (Nat.pow_le_pow_right (by decide) (by
      simp only [Finset.mem_range] at hi; omega))
    rw [digit,Nat.div_eq_of_lt hh,Nat.zero_mod,pow_zero]
  rw [he,← Weight.deg_large _ hw m 39 (by decide)]
  exact aux _ le_rfl

theorem Slots.row (h : Slots t v f) (hg : good point.w point.w d d p = true)
    (hc : small_codes p = true) :
    Valid t v (eval u.jets p*t.z^d) (Triple.row f d p) := by
  induction p with
  | nil =>
    intro _
    simp only [eval_nil,zero_mul,Triple.row,List.map_nil,total,collect,val,eval_nil]
    exact Fits.const t (zero_mem _)
  | cons e p ih =>
    simp only [small_codes,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hc
    simp only [good,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hg
    rw [eval_cons,add_mul]
    apply valid_cons _ (ih hg.2 hc.2)
    have he := ((integer t v e.1).mul (h.mono hc.1)).mul
      ((uniform t v).pow (d-deg point.w e.2).toNat)
    rwa [← zpow_natCast,Int.toNat_of_nonneg (sub_nonneg.mpr hg.1.1),← mul_assoc,
      mul_assoc _ (t.z^_),← zpow_add₀ t.nz,add_sub_cancel] at he

end
end QS.ClockExclusion.Triple
