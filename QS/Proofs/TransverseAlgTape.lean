module

public import QS.Proofs.TransverseAlgWindow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Arbitrary nonnegative slots at a prescribed Laurent pole bound. Expand a convolution only at
the requested output slot. -/

@[expose] public section

namespace QS.RankTransverse.V.Fast

open QS.RankOne QS.ParticularAlg.Fast HahnSeries LaurentSeries

noncomputable section

variable {F : Type} [Field F]

structure Tape (F : Type) where
  get : ℕ → F

namespace Tape

def pure (a : F) : Tape F := ⟨fun i => if i = 0 then a else 0⟩
def series (f : F⸨X⸩) : Tape F := ⟨fun i => f.coeff i⟩
def add (a b : Tape F) : Tape F := ⟨fun i => a.get i + b.get i⟩
def mul (a b : Tape F) : Tape F :=
  ⟨fun i => ∑ j ∈ Finset.range (i+1), a.get j * b.get (i-j)⟩
def pow (a : Tape F) : ℕ → Tape F
  | 0 => pure 1
  | n+1 => (pow a n).mul a
def up (a : Tape F) : Tape F := ⟨fun i => if i = 0 then 0 else a.get (i-1)⟩
def phase [Algebra ℂ F] (a : Tape F) (m : ℤ) (L : Derivation ℂ F F) : Tape F :=
  ⟨fun i => shift L (i-m) (a.get i)⟩

variable (a b : Tape F) (i : ℕ)

theorem get_add : (a.add b).get i = a.get i + b.get i := rfl
theorem get_series (f : F⸨X⸩) : (series f).get i = f.coeff i := rfl
theorem get_pure (x : F) : (Tape.pure x).get i = if i = 0 then x else 0 := rfl
theorem get_up : a.up.get i = if i = 0 then 0 else a.get (i-1) := rfl
theorem get_phase [Algebra ℂ F] (m : ℤ) (L : Derivation ℂ F F) :
    (a.phase m L).get i = shift L (i-m) (a.get i) := rfl
theorem get_mul : (a.mul b).get i =
    ∑ j ∈ Finset.range (i+1), a.get j * b.get (i-j) := rfl

theorem pure_mul (x : F) : ((Tape.pure x).mul a).get i = x*a.get i := by
  rw [get_mul,Finset.sum_eq_single 0]
  · simp [get_pure]
  · intro j _ hj
    simp [get_pure,hj]
  simp

theorem mul_pure (x : F) : (a.mul (Tape.pure x)).get i = a.get i*x := by
  rw [get_mul,Finset.sum_eq_single i]
  · simp [get_pure]
  · intro j hj ne
    rw [Finset.mem_range] at hj
    simp [get_pure,show i-j ≠ 0 by omega]
  simp

end Tape

structure Expand (m : ℤ) (f : F⸨X⸩) (x : Tape F) : Prop where
  reg : QS.ParticularAlg.Fast.Regular (scaled m f)
  slot (i : ℕ) : (scaled m f).coeff i = x.get i

namespace Expand

variable {m n : ℤ} {f g : F⸨X⸩} {x y : Tape F}

theorem vanish (h : Expand m f x) (e : f = 0) (i : ℕ) : x.get i = 0 := by
  rw [← h.slot,e,scaled,mul_zero,coeff_zero]

theorem add (h : Expand m f x) (k : Expand m g y) : Expand m (f+g) (x.add y) := by
  constructor
  · rw [Reads.scaled_add]
    exact h.reg.add k.reg
  intro i
  rw [Reads.scaled_add,coeff_add,h.slot,k.slot]
  rfl

theorem mul (h : Expand m f x) (k : Expand n g y) : Expand (m+n) (f*g) (x.mul y) := by
  constructor
  · rw [Reads.scaled_mul]
    exact h.reg.mul k.reg
  intro i
  rw [Reads.scaled_mul,Tape.get_mul]
  simp only [← h.slot,← k.slot]
  obtain ⟨u,hu⟩ := (val_le_one_iff_eq_coe F _).mp (Regular.regular_iff.mp h.reg)
  obtain ⟨v,hv⟩ := (val_le_one_iff_eq_coe F _).mp (Regular.regular_iff.mp k.reg)
  rw [← hu,← hv,← map_mul]
  simp only [PowerSeries.coeff_coe,Int.natAbs_natCast,PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
    PowerSeries.coeff i u * PowerSeries.coeff j v) i

theorem basic (g : F⸨X⸩) (e : QS.ParticularAlg.Fast.Regular g) :
    Expand 0 g (Tape.series g) := by
  have q : scaled 0 g = g := one_mul _
  exact ⟨q.symm ▸ e,fun _ => by rw [q]; rfl⟩

theorem mono (i : ℤ) (a : F) : Expand (-i) (single i a) (Tape.pure a) := by
  refine ⟨(Reads.single_slot _ _).reg,?_⟩
  intro j
  simp [scaled,single_mul_single,coeff_single,Tape.get_pure]

theorem one : Expand 0 (1:F⸨X⸩) (Tape.pure 1) := mono 0 1

theorem real [Algebra ℝ F] (t : ℝ) :
    Expand 0 (algebraMap ℝ F⸨X⸩ t) (Tape.pure (algebraMap ℝ F t)) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]
  exact mono 0 _

theorem num [Algebra ℝ F] (i : ℕ) [i.AtLeastTwo] :
    Expand 0 (OfNat.ofNat i : F⸨X⸩) (Tape.pure (OfNat.ofNat i)) := by
  simpa only [map_ofNat] using real (F := F) (OfNat.ofNat i)

theorem neg [Algebra ℝ F] (h : Expand m f x) :
    Expand m (-f) ((Tape.pure (-1)).mul x) := by
  simpa only [map_neg,map_one,Int.zero_add,neg_one_mul] using (real (-1)).mul h

theorem frac [Algebra ℝ F] (h : Expand m f x) (i : ℕ) [i.AtLeastTwo] :
    Expand m (f/OfNat.ofNat i) (x.mul (Tape.pure (OfNat.ofNat i)⁻¹)) := by
  simpa only [map_inv₀,map_ofNat,div_eq_mul_inv,Int.add_zero] using h.mul (real (OfNat.ofNat i)⁻¹)

theorem pow (h : Expand m f x) (i : ℕ) : Expand (m*i) (f^i) (x.pow i) := by
  induction i with
  | zero => simpa [Tape.pow] using (one (F := F))
  | succ i ih => simpa [Tape.pow,pow_succ,mul_add] using ih.mul h

theorem up (h : Expand m f x) : Expand (m+1) f x.up := by
  have e : scaled (m+1) f = single 1 1 * scaled m f := by
    rw [scaled,scaled,← mul_assoc,single_mul_single,one_mul,add_comm]
  constructor
  · intro i hi
    rw [e,coeff_single_mul,h.reg _ (by omega),mul_zero]
  rintro (_|i)
  · rw [e,coeff_single_mul,h.reg _ (by decide),mul_zero]; rfl
  rw [e,coeff_single_mul,one_mul,Nat.cast_succ,add_sub_cancel_right,h.slot,
    Tape.get_up,ite_eq_right (by omega),Nat.add_sub_cancel]

theorem diff [Algebra ℂ F] (h : Expand m f x) (L : Derivation ℂ F F) :
    Expand m (delta L f) (x.phase m L) := by
  have e (i : ℤ) : (scaled m (delta L f)).coeff i = shift L (i-m) ((scaled m f).coeff i) := by
    simp only [scaled,coeff_single_mul,one_mul,coeff_delta,shift]
  constructor
  · intro i hi
    rw [e,h.reg _ hi]
    simp [shift]
  intro i
  rw [e,h.slot]
  rfl

end Expand

variable [Algebra ℂ F] [Algebra ℝ F] (w : Frame F) (c : Profile)

namespace Frame

def negative : Tape F := (Tape.pure (-1)).mul (Tape.series w.v)

theorem expansionK : Expand 2 (w.state c).K (Tape.pure (-4)) := by
  change Expand 2 (-4*single (-2:ℤ) (1:F)) _
  rw [show (-4:F⸨X⸩) = single (0:ℤ) (-4) by
    simpa only [map_neg,map_ofNat] using (constant_map (F := F) (-4)),single_mul_single]
  simp only [mul_one,zero_add]
  exact Expand.mono (-2) (-4:F)

theorem expansionR : Expand (-2) (w.state c).r (Tape.pure (-1/4)) := by
  change Expand (-2) (-single (2:ℤ) (1:F)/4) _
  rw [div_eq_mul_inv,show (4:F⸨X⸩)⁻¹ = single (0:ℤ) (4⁻¹) by
    simpa only [map_inv₀,map_ofNat] using (constant_map (F := F) (4⁻¹)),
    ← single_neg,single_mul_single,add_zero,← div_eq_mul_inv]
  exact Expand.mono _ _

theorem expansionX : Expand 1 (w.state c).X (Tape.series w.x) := by
  constructor
  · simpa [scaled,state,← mul_assoc,single_mul_single] using w.regular.1
  intro i
  simp [scaled,state,← mul_assoc,single_mul_single,Tape.get_series]

theorem expansionP : Expand 1 (w.state c).p ((Tape.series w.x).add (Tape.series w.v)) := by
  constructor
  · simpa [scaled,state,← mul_assoc,single_mul_single] using w.regular.1.add w.regular.2.1
  intro i
  simp [scaled,state,← mul_assoc,single_mul_single,Tape.get_series,Tape.get_add]

theorem expansionT : Expand 1 (w.state c).T (Tape.series w.u) := by
  constructor
  · simpa [scaled,state,← mul_assoc,single_mul_single] using w.regular.2.2
  intro i
  simp [scaled,state,← mul_assoc,single_mul_single,Tape.get_series]

theorem expansionD {m : ℤ} {f : F⸨X⸩} {x : Tape F} (h : Expand m f x) :
    Expand (1+m) ((w.state c).D f) (w.negative.mul (x.phase m w.L)) := by
  have k : Expand 1 (-single (-1:ℤ) 1*w.v) w.negative := by
    rw [show -single (-1:ℤ) (1:F) = single (-1) (-1) by simp]
    exact (Expand.mono (-1) (-1)).mul (Expand.basic _ w.regular.2.1)
  exact k.mul (h.diff w.L)

end Frame

end

end QS.RankTransverse.V.Fast
