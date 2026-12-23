module

public import QS.Proofs.AlgFastRowsDelta
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Use the actual expansion through order four. Slots 1,2,4 are
the three horizontal first coefficients, then 39 through 47 are
successive triples of coefficients of orders 2 through 4. Every
further block of nine stores one more logarithmic derivative. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows.Code.Low

open HahnSeries LaurentSeries Cert ActiveClock Packed

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {p : PressureData} {s : ℝ}
  {w : Frame p s F} {f : F⸨X⸩} {y : ℕ → F}

def stateAt (w : Frame p s F) : ℕ → F
  | 0 => w.X.coeff 2
  | 1 => w.V.coeff 2
  | 2 => w.U.coeff 2
  | 3 => w.X.coeff 3
  | 4 => w.V.coeff 3
  | 5 => w.U.coeff 3
  | 6 => w.X.coeff 4
  | 7 => w.V.coeff 4
  | _ => w.U.coeff 4

def base (w : Frame p s F) : ℕ → F
  | 0 => 1
  | 1 => w.X.coeff 1
  | 2 => w.V.coeff 1
  | 4 => w.U.coeff 1
  | 6 => algebraMap ℂ F (constants p s 2)
  | 7 => 0
  | 8 => algebraMap ℂ F w.κ⁻¹
  | i => algebraMap ℂ F (constants p s i)

def point (w : Frame p s F) (i : ℕ) : F :=
  if i < 39 then base w i
  else w.L^[(i-39)/9] (stateAt w ((i-39)%9))

theorem next (w : Frame p s F) {i : ℕ} (h : 39 ≤ i) :
    w.L (point w i) = point w (i+9) := by
  rw [point,point,ite_eq_right (by omega),ite_eq_right (by omega),
    show i+9-39 = i-39+9 from by omega,Nat.add_mod_right,Nat.add_div_right _ (by decide),
    Function.iterate_succ_apply']

def idx (i : ℕ) := if i < 39 then i else 7

theorem profile (w : Frame p s F) : Profiles p s (point w) idx := by
  refine ⟨rfl,rfl,rfl,rfl,fun j => ?_⟩
  unfold idx
  split
  · rename_i h
    exact ⟨by omega,by rw [point,ite_eq_left h]; rfl⟩
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 39 ≤ j+25)
    rw [hk,add_comm 39]
    exact ⟨by decide,by
      change (0:F) = algebraMap ℂ F ((0:ℝ):ℂ)
      rw [Complex.ofReal_zero,map_zero]⟩

theorem vals (w : Frame p s F) : Values low .plain (point w) :=
  ⟨rfl,fun h => (lt_irrefl (0:ℤ) h).elim,fun h => (lt_irrefl (0:ℤ) h).elim,
    fun _ _ h => (lt_irrefl (0:ℤ) h).elim⟩

theorem bound {n : ℤ} (h : Regular f) : Bound .plain n 0 f :=
  ⟨h,fun i _ hi => h _ (by omega)⟩

def mark (j : ℕ) : ℕ → Packed := Nat.rec (v j) (fun _ q => times (v 0) q)

omit [Algebra ℂ F] in
theorem mark_val (hy : y 0 = 1) {j : ℕ} (hj : j ≠ 0) (i : ℕ) :
    Gives (atZ y) (mark j i) (single (i:ℤ) (y j)) := by
  induction i with
  | zero =>
    simpa [atZ,hj,mark] using var (atZ y) j
  | succ i ih =>
    have hv : Gives (atZ y) (v 0) (single 1 1) := by simpa [atZ,hy] using var (atZ y) 0
    rw [Nat.cast_succ,add_comm (i:ℤ),show single (1+(i:ℤ)) (y j) =
          single 1 1 * single (i:ℤ) (y j) from by rw [single_mul_single,one_mul]]
    exact hv.mul ih

/-- A zero constant is the empty sum. This keeps the sorted term lists
free of explicit zero terms for the equality checks. -/
def constantTerm (c : ℤ) := if c = 0 then raw [] else const c

omit [Algebra ℂ F] in
theorem constantTerm_val {K : Type} [CommRing K] (z : ℕ → K) (c : ℤ) :
    Gives z (constantTerm c) (c:K) := by
  by_cases he : c = 0
  · rw [constantTerm,ite_eq_left he,he,Int.cast_zero]
    exact fun _ => eval_nil _
  · rw [constantTerm,ite_eq_right he]
    exact num _ _

def series (c : ℤ) (j k : ℕ) :=
  plus (plus (plus (plus (constantTerm c) (mark j 1)) (mark k 2))
    (mark (k+3) 3)) (mark (k+6) 4)

theorem series_rep (hy : y 0 = 1) (hf : Regular f) (c : ℤ) {j k : ℕ}
    (hj : j ≠ 0) (hk : k ≠ 0)
    (h₀ : f.coeff 0 = c) (h₁ : f.coeff 1 = y j) (h₂ : f.coeff 2 = y k)
    (h₃ : f.coeff 3 = y (k+3)) (h₄ : f.coeff 4 = y (k+6)) :
    Rep low .plain y (series c j k) f := by
  intro ho
  have he := ((((constantTerm_val (atZ y) c).add (mark_val hy hj 1)).add (mark_val hy hk 2)).add
    (mark_val hy (by omega : k+3 ≠ 0) 3)).add (mark_val hy (by omega : k+6 ≠ 0) 4)
  refine ⟨bound hf,?_⟩
  rw [series,he ho,int_single]
  simp only [Nat.cast_ofNat,Nat.cast_one]
  suffices ∀ i : ℤ, i ≤ 4 → f.coeff i =
      (single (0:ℤ) (c:F) + single 1 (y j) + single 2 (y k) + single 3 (y (k+3)) +
        single 4 (y (k+6))).coeff i by
    constructor
    · intro i hi
      rw [coeff_sub,this i (by omega),sub_self]
    · intro i hi _
      rw [coeff_sub,this i hi,sub_self]
  intro i hi
  rcases lt_or_ge i 0 with hh|hh
  · rw [hf i hh]
    simp only [coeff_add,coeff_single_of_ne (show i ≠ 0 by omega),
      coeff_single_of_ne (show i ≠ 1 by omega),coeff_single_of_ne (show i ≠ 2 by omega),
      coeff_single_of_ne (show i ≠ 3 by omega),coeff_single_of_ne (show i ≠ 4 by omega),add_zero]
  · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> norm_num [h₀,h₁,h₂,h₃,h₄,coeff_single]

end

end QS.ParticularAlg.Fast.Rows.Code.Low
