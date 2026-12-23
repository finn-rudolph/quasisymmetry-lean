module

public import QS.Proofs.TransverseAlgFrame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The first four coefficients at a given pole bound. The order may be negative. Retain the
logarithm in differentiation. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

@[ext] structure Four (F : Type) where
  a : F
  b : F
  c : F
  d : F

namespace Four

def const (a : F) : Four F := ⟨a,0,0,0⟩
def add (x y : Four F) : Four F := ⟨x.a+y.a,x.b+y.b,x.c+y.c,x.d+y.d⟩
def mul (x y : Four F) : Four F :=
  ⟨x.a*y.a, x.a*y.b+x.b*y.a, x.a*y.c+x.b*y.b+x.c*y.a,
    x.a*y.d+x.b*y.c+x.c*y.b+x.d*y.a⟩
def pow (x : Four F) : ℕ → Four F
  | 0 => const 1
  | n+1 => (pow x n).mul x
def up (x : Four F) : Four F := ⟨0,x.a,x.b,x.c⟩
def diff [Algebra ℂ F] (x : Four F) (m : ℤ) (L : Derivation ℂ F F) : Four F :=
  ⟨shift L (-m) x.a,shift L (1-m) x.b,shift L (2-m) x.c,shift L (3-m) x.d⟩

end Four

def scaled (m : ℤ) (f : F⸨X⸩) := single m 1 * f

structure Reads (m : ℤ) (f : F⸨X⸩) (x : Four F) : Prop where
  reg : QS.ParticularAlg.Fast.Regular (scaled m f)
  a : (scaled m f).coeff 0 = x.a
  b : (scaled m f).coeff 1 = x.b
  c : (scaled m f).coeff 2 = x.c
  d : (scaled m f).coeff 3 = x.d

namespace Reads

variable {m n : ℤ} {f g : F⸨X⸩} {x y : Four F}

theorem change (h : Reads m f x) (e : x = y) : Reads m f y := e ▸ h

theorem vanish (h : Reads m f x) (e : f = 0) :
    x.b = 0 ∧ x.c = 0 ∧ x.d = 0 := by
  simp only [← h.b,← h.c,← h.d,e,scaled,mul_zero,coeff_zero,and_self]

theorem scaled_add : scaled m (f+g) = scaled m f + scaled m g := mul_add _ _ _

theorem scaled_mul : scaled (m+n) (f*g) = scaled m f * scaled n g := by
  unfold scaled
  rw [mul_mul_mul_comm (single m 1) f (single n 1) g,single_mul_single,one_mul]

theorem add (h : Reads m f x) (k : Reads m g y) : Reads m (f+g) (x.add y) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [scaled_add]
    exact h.reg.add k.reg
  all_goals simp only [scaled_add,coeff_add,h.a,h.b,h.c,h.d,k.a,k.b,k.c,k.d,Four.add]

-- Compute the product coefficients in all four slots by convolution.
private theorem conv (hf : QS.ParticularAlg.Fast.Regular f)
    (hg : QS.ParticularAlg.Fast.Regular g) (i : ℕ) :
    (f*g).coeff i = ∑ j ∈ Finset.range (i+1), f.coeff j * g.coeff ((i-j:ℕ):ℤ) := by
  obtain ⟨u,rfl⟩ := (val_le_one_iff_eq_coe F f).mp (Regular.regular_iff.mp hf)
  obtain ⟨v,rfl⟩ := (val_le_one_iff_eq_coe F g).mp (Regular.regular_iff.mp hg)
  rw [← map_mul]
  simp only [PowerSeries.coeff_coe, Int.natAbs_natCast, PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i u * PowerSeries.coeff j v) i

theorem mul (h : Reads m f x) (k : Reads n g y) : Reads (m+n) (f*g) (x.mul y) := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> rw [scaled_mul]
  · exact h.reg.mul k.reg
  · rw [h.reg.product k.reg,h.a,k.a]; rfl
  · simpa [Finset.sum_range_succ,h.a,h.b,k.a,k.b,Four.mul] using conv h.reg k.reg 1
  · simpa [Finset.sum_range_succ,h.a,h.b,h.c,k.a,k.b,k.c,Four.mul] using conv h.reg k.reg 2
  · simpa [Finset.sum_range_succ,h.a,h.b,h.c,h.d,k.a,k.b,k.c,k.d,Four.mul] using conv h.reg k.reg 3

theorem basic (g : F⸨X⸩) (e : QS.ParticularAlg.Fast.Regular g) :
    Reads 0 g ⟨g.coeff 0,g.coeff 1,g.coeff 2,g.coeff 3⟩ := by
  have q : scaled 0 g = g := one_mul _
  constructor <;> rw [q]
  · exact e
  all_goals rfl

theorem single_slot (i : ℤ) (a : F) : Reads (-i) (single i a) (Four.const a) := by
  have e : scaled (-i) (single i a) = single 0 a := by
    rw [scaled,single_mul_single,neg_add_cancel,one_mul]
  constructor <;> rw [e]
  · intro j hj
    simp [hj.ne]
  all_goals norm_num [Four.const]

theorem one : Reads 0 (1:F⸨X⸩) (Four.const 1) := single_slot 0 1

theorem real [Algebra ℝ F] (t : ℝ) :
    Reads 0 (algebraMap ℝ F⸨X⸩ t) (Four.const (algebraMap ℝ F t)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  exact single_slot 0 _

theorem num [Algebra ℝ F] (i : ℕ) [i.AtLeastTwo] :
    Reads 0 (OfNat.ofNat i : F⸨X⸩) (Four.const (OfNat.ofNat i)) := by
  simpa only [map_ofNat] using real (F := F) (OfNat.ofNat i)

theorem neg [Algebra ℝ F] (h : Reads m f x) :
    Reads m (-f) ((Four.const (-1)).mul x) := by
  simpa only [map_neg,map_one,Int.zero_add,neg_one_mul] using (real (-1)).mul h

theorem frac [Algebra ℝ F] (h : Reads m f x) (i : ℕ) [i.AtLeastTwo] :
    Reads m (f/OfNat.ofNat i) (x.mul (Four.const (OfNat.ofNat i)⁻¹)) := by
  simpa only [map_inv₀,map_ofNat,div_eq_mul_inv,Int.add_zero] using h.mul (real (OfNat.ofNat i)⁻¹)

theorem pow (h : Reads m f x) (i : ℕ) :
    Reads (m*i) (f^i) (x.pow i) := by
  induction i with
  | zero => simpa [Four.pow] using (one (F := F))
  | succ i ih => simpa [Four.pow,pow_succ,mul_add] using ih.mul h

theorem up (h : Reads m f x) : Reads (m+1) f x.up := by
  have e : scaled (m+1) f = single 1 1 * scaled m f := by
    rw [scaled,scaled,← mul_assoc,single_mul_single,one_mul,add_comm]
  constructor <;> rw [e]
  · intro i hi
    rw [coeff_single_mul,h.reg _ (by omega),mul_zero]
  · rw [coeff_single_mul,h.reg _ (by decide),mul_zero]; rfl
  all_goals norm_num [coeff_single_mul,h.a,h.b,h.c,Four.up]

theorem drop (h : Reads m f x) (i : ℕ) : Reads (m+4+i) f (Four.const 0) := by
  induction i with
  | zero =>
    rw [show m+4+((0:ℕ):ℤ) = m+1+1+1+1 by omega]
    exact h.up.up.up.up
  | succ i ih => rw [Nat.cast_succ,← add_assoc]; exact ih.up

theorem diff [Algebra ℂ F] (h : Reads m f x) (L : Derivation ℂ F F) :
    Reads m (delta L f) (x.diff m L) := by
  have e (i : ℤ) : (scaled m (delta L f)).coeff i = shift L (i-m) ((scaled m f).coeff i) := by
    simp only [scaled,coeff_single_mul,one_mul,coeff_delta,shift]
  constructor
  · intro i hi
    rw [e,h.reg _ hi]
    simp [shift]
  all_goals simp only [e,h.a,h.b,h.c,h.d,zero_sub,Four.diff]

end Reads

end

end QS.RankTransverse.V.Fast
