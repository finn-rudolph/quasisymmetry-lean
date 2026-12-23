module

public import QS.Proofs.MixedArcReduceAlg
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Transfer rules for an equation modulo the maximal ideal. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [Algebra ℝ K]

namespace Specialize.Reduction

variable {p : Germ K} {R : Type u} [Field R] [Algebra ℝ R] [CharZero K] [CharZero R]
    {ψ : regular p →ₐ[ℝ] R} {D : R → R}
    {a b : K} {x y : R}

structure Image (r : Reduction ψ D) (a : K) (x : R) : Prop where
  reg : p.Reg a
  eq : r.val a = x

variable {r : Reduction ψ D}

theorem lift (r : Reduction ψ D) (ha : p.Reg a) : r.Image a (r.val a) := ⟨ha,rfl⟩
theorem const (r : Reduction ψ D) (c : ℝ) :
    r.Image (algebraMap ℝ K c) (algebraMap ℝ R c) := ⟨p.real c,r.real c⟩
theorem num (r : Reduction ψ D) (n : ℕ) [n.AtLeastTwo] :
    r.Image (OfNat.ofNat n : K) (OfNat.ofNat n : R) := by
  simpa only [map_ofNat] using r.const (OfNat.ofNat n)
theorem unit (r : Reduction ψ D) : r.Image 1 1 := ⟨p.one,r.one⟩

theorem Image.add (ha : r.Image a x) (hb : r.Image b y) : r.Image (a+b) (x+y) :=
  ⟨ha.reg.add hb.reg,by rw [r.add ha.reg hb.reg,ha.eq,hb.eq]⟩
theorem Image.sub (ha : r.Image a x) (hb : r.Image b y) : r.Image (a-b) (x-y) :=
  ⟨ha.reg.sub hb.reg,by rw [r.sub ha.reg hb.reg,ha.eq,hb.eq]⟩
theorem Image.neg (ha : r.Image a x) : r.Image (-a) (-x) :=
  ⟨ha.reg.neg,by rw [r.neg ha.reg,ha.eq]⟩
theorem Image.mul (ha : r.Image a x) (hb : r.Image b y) : r.Image (a*b) (x*y) :=
  ⟨ha.reg.prod hb.reg,by rw [r.mul ha.reg hb.reg,ha.eq,hb.eq]⟩
theorem Image.pow (ha : r.Image a x) (n : ℕ) : r.Image (a^n) (x^n) :=
  ⟨ha.reg.power n,by rw [r.pow ha.reg,ha.eq]⟩
theorem Image.half (ha : r.Image a x) : r.Image (a/2) (x/2) := by
  simpa only [map_inv₀,map_ofNat,div_eq_mul_inv] using ha.mul (r.const (2:ℝ)⁻¹)
theorem Image.deriv (ha : r.Image a x) : r.Image (p.D a) (D x) :=
  ⟨ha.reg.deriv,by rw [r.deriv ha.reg,ha.eq]⟩
theorem Image.equiv (ha : r.Image a x) (hb : r.Image b y) (h : p.v.Small (a-b) 0) :
    x = y := by
  have hv := r.van (a := a-b) ⟨sub_mem ha.reg.mem hb.reg.mem,h⟩
  rw [(ha.sub hb).eq] at hv
  exact sub_eq_zero.mp hv

end Specialize.Reduction

end
end QS.RankMixed.MixedArc
