module

public import QS.Proofs.AlgFastRowsBound
public import QS.Lib.ParticularAlgM
import QS.Lib.CertSum
import Mathlib.Tactic.Ring

/-! Normalize the unrestricted pressure rows at the fast frame.
A monomial of jet weight m acquires the explicit factor z^(n−m).
The inverse curvature has weight −1. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Rows

open HahnSeries LaurentSeries Cert RowLift Weight Symbols

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] {d : PressureData} {s : ℝ}
  {w : Frame d s F} {r : ℤ}

def cost : ℕ → ℤ
  | 1 => -1
  | 9 | 16 => 5
  | 10 | 17 => 6
  | i => Fast.weight i

def amount (m : ℕ) : ℕ → ℤ :=
  Nat.rec 0 fun i u => Int.add u (Int.mul (cost i) (digit m i))

def gap (n : ℕ) (m : ℕ) : ℤ := Int.sub n (amount m 39)

def fits (n : ℕ) (p : CPoly) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun t _ r => Nat.blt t.2 (Nat.pow 256 39) && decide (0 ≤ gap n t.2) && r) p

def top (n : ℕ) (p : CPoly) : CPoly :=
  List.rec (motive := fun _ => CPoly) []
    (fun t _ q => bif decide (gap n t.2 = 0) then t :: q else q) p

def norm (n : ℕ) (y : ℕ → F⸨X⸩) : CPoly → F⸨X⸩
  | [] => 0
  | t :: p => mon F (gap n t.2) * ((t.1:F⸨X⸩) * mono y t.2) + norm n y p

omit [Algebra ℂ F] in
theorem mon_add (i j : ℤ) : mon F (i+j) = mon F i * mon F j := by
  rw [mon, mon, mon, single_mul_single, one_mul]

omit [Algebra ℂ F] in
theorem mon_zero : mon F 0 = 1 := single_zero_one

omit [Algebra ℂ F] in
theorem mon_pow (i : ℤ) (j : ℕ) : mon F (i*j) = mon F i ^ j := by
  induction j with
  | zero => simp [mon_zero]
  | succ j ih => rw [Nat.cast_succ, mul_add, mul_one, mon_add, ih, pow_succ]

omit [Algebra ℂ F] in
theorem norm_eval (n : ℕ) {y u : ℕ → F⸨X⸩} {p : CPoly}
    (hp : fits n p = true) (hu : ∀ j, mon F (cost j) * u j = y j) :
    norm n y p = mon F n * Cert.eval u p := by
  induction p with
  | nil => rw [norm,eval_nil,mul_zero]
  | cons t p ih =>
    simp only [fits, Bool.and_eq_true,Nat.blt_eq] at hp
    have hx : mono y t.2 = mon F (amount t.2 39) * mono u t.2 := by
      rw [mono_eq_prod_lt _ hp.1.1, mono_eq_prod_lt _ hp.1.1]
      suffices ∀ k, (∏ i ∈ Finset.range k, y i ^ digit t.2 i) =
          mon F (amount t.2 k)*(∏ i ∈ Finset.range k, u i ^ digit t.2 i) from this 39
      intro k
      induction k with
      | zero => rw [Finset.range_zero, Finset.prod_empty, Finset.prod_empty, show amount t.2 0 = 0 from rfl,
          mon_zero,one_mul]
      | succ k hh =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, hh, ← hu, mul_pow,
          show amount t.2 (k+1) = amount t.2 k + cost k * digit t.2 k from rfl, mon_add, mon_pow,
          mul_mul_mul_comm]
    have hm : mon F n = mon F (gap n t.2) * mon F (amount t.2 39) := by
      rw [← mon_add,show gap n t.2 = (n:ℤ) - amount t.2 39 from rfl,sub_add_cancel]
    rw [norm, hx, ih hp.2, eval_cons, mul_add, hm]
    ring

/-- The normalized jet of an expression of weight k. -/
def step (L : Derivation ℂ F F) (V : F⸨X⸩) (k : ℕ) (f : F⸨X⸩) :=
  V * ((k:F⸨X⸩)*f - delta L f)

structure Triple (F : Type) [Field F] where
  X : F⸨X⸩
  V : F⸨X⸩
  U : F⸨X⸩

def actual (w : Frame d s F) : Triple F := ⟨w.X,w.V,w.U⟩

def Triple.jet (a : Triple F) (L : Derivation ℂ F F) (f : F⸨X⸩) : ℕ → F⸨X⸩
  | 0 => f
  | k+1 => step L a.V (k+1) (a.jet L f k)

def Triple.args (a : Triple F) (w : Frame d s F) : ℕ → F⸨X⸩
  | 0 => algebraMap ℂ F⸨X⸩ w.κ
  | 1 => algebraMap ℂ F⸨X⸩ w.κ⁻¹
  | 4 => a.X
  | 5 => a.X+a.V
  | 6 => a.jet w.L (a.X+a.V) 1
  | 7 => a.jet w.L (a.X+a.V) 2
  | 8 => a.jet w.L (a.X+a.V) 3
  | 9 => a.jet w.L (a.X+a.V) 4
  | 10 => a.jet w.L (a.X+a.V) 5
  | 12 => a.U
  | 13 => a.jet w.L a.U 1
  | 14 => a.jet w.L a.U 2
  | 15 => a.jet w.L a.U 3
  | 16 => a.jet w.L a.U 4
  | 17 => a.jet w.L a.U 5
  | 23 | 24 => 0
  | i => algebraMap ℂ F⸨X⸩ (constants d s i)

def Triple.ric (a : Triple F) (w : Frame d s F) :=
  let n := algebraMap ℂ F⸨X⸩ (d.profiles.n:ℂ)
  let l := algebraMap ℂ F⸨X⸩ w.κ⁻¹
  step w.L a.V 1 a.X - (a.X^2 + (-(mon F 6 * l^4) * n^2 +
    mon F 3 * (2*l^2*n*a.U) + mon F 2 * n^2))

theorem fitsQ : fits 4 jet_Q2_0 = true := by decide +kernel
theorem fitsC : fits 5 angularRow = true := by decide +kernel
theorem fitsM : fits 5 ParticularAlg.Rows.Mrow = true := by decide +kernel

theorem topQ : top 4 jet_Q2_0 = Weight.top Fast.weight 4 jet_Q2_0 := by decide +kernel
theorem topC : top 5 angularRow = Weight.top Fast.weight 5 angularRow := by decide +kernel

end

end QS.ParticularAlg.Fast.Rows
