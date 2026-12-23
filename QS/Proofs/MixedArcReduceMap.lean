module

public import QS.Proofs.MixedArcSpecialize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Evaluation of bounded elements in the residue field and on subfields of coefficients. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

universe u
variable {K : Type u} [Field K] [Algebra ℝ K]

namespace Specialize

variable {p : Germ K} {R : Type u} [Field R] [Algebra ℝ R]
    {ψ : regular p →ₐ[ℝ] R} {D : R → R} {a b : K}

namespace Reduction

variable (r : Reduction ψ D)

open Classical in
def val (_r : Reduction ψ D) (a : K) : R :=
  if h : p.Reg a then ψ ⟨a,h⟩ else 0

theorem eval (ha : p.Reg a) : r.val a = ψ ⟨a,ha⟩ := by simp [val,ha]
theorem zero : r.val 0 = 0 := (r.eval (p.zero 0).term).trans (map_zero ψ)
theorem one : r.val 1 = 1 := (r.eval p.one).trans (map_one ψ)
theorem real (c : ℝ) : r.val (algebraMap ℝ K c) = algebraMap ℝ R c :=
  (r.eval (p.real c)).trans (ψ.commutes c)
theorem add (ha : p.Reg a) (hb : p.Reg b) : r.val (a+b) = r.val a+r.val b := by
  rw [r.eval (ha.add hb),r.eval ha,r.eval hb]
  exact map_add ψ ⟨a,ha⟩ ⟨b,hb⟩
theorem sub (ha : p.Reg a) (hb : p.Reg b) : r.val (a-b) = r.val a-r.val b := by
  rw [r.eval (ha.sub hb),r.eval ha,r.eval hb]
  exact map_sub ψ ⟨a,ha⟩ ⟨b,hb⟩
theorem mul (ha : p.Reg a) (hb : p.Reg b) : r.val (a*b) = r.val a*r.val b := by
  rw [r.eval (ha.prod hb),r.eval ha,r.eval hb]
  exact map_mul ψ ⟨a,ha⟩ ⟨b,hb⟩
theorem neg (ha : p.Reg a) : r.val (-a) = -r.val a := by
  rw [r.eval ha.neg,r.eval ha]
  exact map_neg ψ ⟨a,ha⟩
theorem pow (ha : p.Reg a) (n : ℕ) : r.val (a^n) = r.val a^n := by
  rw [r.eval (ha.power n),r.eval ha]
  exact map_pow ψ ⟨a,ha⟩ n
theorem deriv (ha : p.Reg a) : r.val (p.D a) = D (r.val a) := by
  rw [r.eval ha.deriv,r.eval ha,r.deriv_eq]
  rfl
theorem van (ha : p.Van a) : r.val a = 0 := by
  rw [r.eval ha.term,r.ker]
  exact ha
theorem nonzero (ma : a ∈ p.F) (ha : p.v.Exact a 0) : r.val a ≠ 0 := by
  rw [r.eval ⟨ma,ha.bound⟩,ne_eq,r.ker]
  exact fun he => ha.absurd he.sm
theorem inv (ma : a ∈ p.F) (ha : p.v.Exact a 0) : r.val a⁻¹ = (r.val a)⁻¹ := by
  have h := r.mul (a := a) (b := a⁻¹) ⟨ma,ha.bound⟩ ⟨inv_mem ma,ha.inv.bound.mono (by norm_num)⟩
  rw [mul_inv_cancel₀ ha.ne,r.one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

end Reduction

structure Units (p : Germ K) (k : IntermediateField ℝ K) : Prop where
  sub : k ≤ p.F
  ord : ∀ a ∈ k, a ≠ 0 → p.v.ord a = 0

namespace Units

variable {k : IntermediateField ℝ K} (h : Units p k)
include h

theorem reg (ha : a ∈ k) : p.Reg a := by
  refine ⟨h.sub ha,?_⟩
  by_cases he : a = 0
  · exact Or.inl he
  exact Or.inr (h.ord _ ha he).ge

theorem map (r : Reduction ψ D) {S : Set K} (he : k = IntermediateField.adjoin ℝ S)
    {L : IntermediateField ℝ R} (hs : ∀ a ∈ S, r.val a ∈ L) (ha : a ∈ k) : r.val a ∈ L := by
  subst k
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact hs _ ha
  | algebraMap c => rw [r.real]; exact L.algebraMap_mem _
  | add a b ha hb ih jh => rw [r.add (h.reg ha) (h.reg hb)]; exact add_mem ih jh
  | mul a b ha hb ih jh => rw [r.mul (h.reg ha) (h.reg hb)]; exact mul_mem ih jh
  | inv a ha ih =>
    by_cases hz : a = 0
    · rw [hz,inv_zero,r.zero]; exact zero_mem _
    rw [r.inv (h.sub ha) ⟨hz,h.ord a ha hz⟩]
    exact inv_mem ih

end Units

end Specialize

end
end QS.RankMixed.MixedArc
