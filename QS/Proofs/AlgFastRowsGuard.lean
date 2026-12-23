module

public import QS.Proofs.AlgFastRowsTests
import QS.Lib.CertSum

/-! An equation can be differentiated, restricted to vanishing
slots and compared with an explicit pivot up to scalar terms. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed RowLift

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F} {y : ℕ → F} {q r : Packed} {a b : F} {zs ks : List ℕ}

def trail (j : ℕ) := (List.range 8).map fun i => j+9*i

def Vanish (w : Frame p s F) (zs : List ℕ) := ∀ i ∈ zs, point w i = 0

theorem Vanish.append (h : Vanish w zs) (k : Vanish w ks) : Vanish w (zs ++ ks) := by
  intro i hi
  exact (List.mem_append.mp hi).elim (h i) (k i)

theorem follows {j : ℕ} (hj : 39 ≤ j) (h : point w j = 0) : Vanish w (trail j) := by
  suffices ∀ i, point w (j+9*i) = 0 by
    intro i hi
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hi
    exact this k
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,← next w (by omega : 39 ≤ j+9*i),ih,map_zero]

def kill (zs : List ℕ) (q : Packed) : Packed :=
  ⟨q.terms.filter (fun t => zs.all fun j => Nat.beq (digit t.2 j) 0),q.ok⟩

theorem killed (hz : Vanish w zs) (h : Gives (point w) q a) :
    Gives (point w) (kill zs q) a := by
  intro ho
  rw [← h ho]
  suffices ∀ r : CPoly, Cert.eval (point w)
      (r.filter (fun t => zs.all fun j => Nat.beq (digit t.2 j) 0)) = Cert.eval (point w) r from
    this q.terms
  intro r
  induction r with
  | nil => rfl
  | cons t r ih =>
    rw [List.filter_cons]
    split
    · rw [eval_cons,ih,eval_cons]
    · rename_i ht
      rw [List.all_eq_true] at ht
      push Not at ht
      obtain ⟨j,hj,hd⟩ := ht
      have hn : digit t.2 j ≠ 0 := fun he => by rw [he,Nat.beq_refl] at hd; contradiction
      rw [eval_cons,mono_sub_unit (point w) hn,hz _ hj,mul_zero,mul_zero,zero_add,ih]

def atRow (i : ℕ) (q : Packed) := (pick i q).subst 0 (const 1)

theorem at_row {i : ℕ} (h : Gives (point w) (pick i q) a) :
    Gives (point w) (atRow i q) a := by
  intro ho
  have he : Gives (point w) (const 1) (point w 0) := by
    rw [(vals w).one]; simpa using num (point w) 1
  exact (subst_val (pick i q) he ho).trans (h (substs_ok (cs := [(0,const 1)]) ho))

def dot (q : Packed) := differentiate (chain 63) (List.range 39) q

theorem profile_fixed (w : Frame p s F) {i : ℕ} (hi : i < 39) : w.L (point w i) = 0 := by
  rw [point,ite_eq_left hi]
  match i with
  | 0 => exact w.L.map_one_eq_zero
  | 1 => exact w.first.1
  | 2 => exact w.first.2.1
  | 4 => exact w.first.2.2
  | 7 => exact map_zero _
  | 3 | 5 | 6 | 8 | _+9 => exact w.L.map_algebraMap _

theorem dot_val (w : Frame p s F) (q : Packed) :
    Gives (point w) (dot q) (w.L (val (point w) q)) := by
  apply Code.diff_val (point w) (w.L.restrictScalars ℤ)
  · intro a ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
    exact next w (i := j+39) (by omega)
  · exact fun i hi => profile_fixed w (List.mem_range.mp hi)

theorem dotted (h : Gives (point w) q a) : Gives (point w) (dot q) (w.L a) := by
  intro ho
  rw [dot_val w q ho,h (by simp only [dot,differentiate,Bool.and_eq_true] at ho; exact ho.1.1)]

theorem dot_zero (h : Gives (point w) q 0) : Gives (point w) (dot q) 0 := by
  simpa only [map_zero] using dotted h

omit [Algebra ℂ F] in
theorem same (h : Gives y q a) (k : Gives y r b) (he : check q r = true) : a = b := by
  have hv := check_eq y he
  simp only [check,Bool.and_eq_true] at he
  rwa [h he.1.1,k he.1.2] at hv

def scale (k : ℤ) (q : Packed) := times (const k) q
def minus (q r : Packed) := plus q (Packed.neg r)

omit [Algebra ℂ F] in
theorem scaled_val (k : ℤ) (h : Gives y q a) : Gives y (scale k q) ((k:F)*a) :=
  (num _ _).mul h

omit [Algebra ℂ F] in
theorem minus_val (h : Gives y q a) (k : Gives y r b) : Gives y (minus q r) (a-b) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

omit [Algebra ℂ F] in
theorem zero_mul_val (h : Gives y q 0) (r : Packed) : Gives y (times q r) 0 := by
  have hr : Gives y r (val y r) := fun _ => rfl
  simpa only [zero_mul] using h.mul hr

omit [Algebra ℂ F] in
theorem minus_multiple (h : Gives y q 0) (k : Gives y r 0) (t : Packed) :
    Gives y (minus q (times r t)) 0 := by
  simpa only [sub_zero] using minus_val h (zero_mul_val k t)

end

end QS.ParticularAlg.Fast.Rows.Code.Low
