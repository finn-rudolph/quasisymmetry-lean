module

public import QS.Proofs.TransverseAlgThin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Keep the integrality proof with each value in the differential residue field. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section


namespace Equal

open QS.MixedArc QS.RankMixed.MixedArc Tilt Specialize

universe u

variable {K : Type u} [Field K] [CharZero K] [Algebra ℝ K]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {P : QS.MixedArc.Germ K} {E : R → R} {ψ : regular P →ₐ[ℝ] R}
variable {σ : Reduction ψ E} {x y : K} {a b : R}

structure Image (σ : Reduction ψ E) (x : K) (a : R) : Prop where
  reg : P.Reg x
  val : σ.val x = a

namespace Image

theorem value (σ : Reduction ψ E) (hx : P.Reg x) : Image σ x (σ.val x) := ⟨hx,rfl⟩

theorem small (σ : Reduction ψ E) (h : P.Van x) : Image σ x 0 := ⟨h.term,σ.van h⟩

theorem real (σ : Reduction ψ E) (a : ℝ) :
    Image σ (algebraMap ℝ K a) (algebraMap ℝ R a) := ⟨P.real _,σ.real _⟩

theorem num (σ : Reduction ψ E) (n : ℕ) [n.AtLeastTwo] :
    Image σ (OfNat.ofNat n) (OfNat.ofNat n) := by
  simpa only [map_ofNat] using real σ (OfNat.ofNat n)

theorem one (σ : Reduction ψ E) : Image σ 1 1 := ⟨P.one,σ.one⟩

theorem add (h : Image σ x a) (t : Image σ y b) : Image σ (x+y) (a+b) :=
  ⟨h.reg.add t.reg,by rw [σ.add h.reg t.reg,h.val,t.val]⟩

theorem sub (h : Image σ x a) (t : Image σ y b) : Image σ (x-y) (a-b) :=
  ⟨h.reg.sub t.reg,by rw [σ.sub h.reg t.reg,h.val,t.val]⟩

theorem mul (h : Image σ x a) (t : Image σ y b) : Image σ (x*y) (a*b) :=
  ⟨h.reg.prod t.reg,by rw [σ.mul h.reg t.reg,h.val,t.val]⟩

theorem sq (h : Image σ x a) : Image σ (x^2) (a^2) := by simpa only [pow_two] using h.mul h

theorem neg (h : Image σ x a) : Image σ (-x) (-a) := ⟨h.reg.neg,by rw [σ.neg h.reg,h.val]⟩

theorem deriv (h : Image σ x a) : Image σ (P.D x) (E a) :=
  ⟨h.reg.deriv,by rw [σ.deriv h.reg,h.val]⟩

theorem replace (h : Image σ x a) (u : x = y) (v : a = b) : Image σ y b := u ▸ v ▸ h

theorem frac (h : Image σ x a) (n : ℕ) [n.AtLeastTwo] :
    Image σ (x/OfNat.ofNat n) (a/OfNat.ofNat n) := by
  simpa only [map_ofNat,map_inv₀,div_eq_mul_inv] using
    h.mul (real σ (OfNat.ofNat n : ℝ)⁻¹)

theorem div (h : Image σ x a) (t : Image σ y b) (e : P.v.Exact y 0) :
    Image σ (x/y) (a/b) := by
  have r : Image σ y⁻¹ b⁻¹ := ⟨⟨inv_mem t.reg.mem,e.inv.bound.mono (by norm_num)⟩,
    by rw [σ.inv t.reg.mem e,t.val]⟩
  simpa only [div_eq_mul_inv] using h.mul r

theorem eq (h : Image σ x a) (t : Image σ y b) (e : x = y) : a = b := by
  rw [← h.val,← t.val,e]

theorem vanish (h : Image σ x a) (e : P.v.Small x 0) : a = 0 :=
  h.val.symm.trans (σ.van ⟨h.reg.mem,e⟩)

theorem ne (h : Image σ x a) (e : P.v.Exact x 0) : a ≠ 0 := by
  rw [← h.val]
  exact σ.nonzero h.reg.mem e

end Image

end Equal

end

end QS.RankTransverse.V
