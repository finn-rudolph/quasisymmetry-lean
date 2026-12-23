module

public import QS.Lib.IndependentClockDimensionScaleChoice
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Transport of a moving projective direction across charts.
Only bounded elements are represented, and no derivative on the
ordinary residue field is asserted. -/

@[expose] public section

namespace QS.IndependentClock.Slice

open ActiveClock MomentField

variable {K F : Type*} [Field K] [Field F] [Algebra ℝ K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {ho : IsOrder o} {π : (flat ho).ring →+* F}

def Rep (π : (flat ho).ring →+* F) (z : K) (w : F) :=
  ∃ u : (flat ho).ring, u.val = z ∧ π u = w

structure Residue (B : IntermediateField ℝ K) (π : (flat ho).ring →+* F)
    [Algebra B F] : Prop where
  zero : ∀ u, π u = 0 ↔ Higher o u.val 0
  over : ∀ u, Over B o u.val ↔ IsAlgebraic B (π u)

namespace Rep

variable {z v : K} {a b : F}

theorem one (π : (flat ho).ring →+* F) : Rep (ho := ho) π 1 1 := ⟨1,rfl,map_one π⟩

theorem num (π : (flat ho).ring →+* F) (m : ℕ) [m.AtLeastTwo] :
    Rep (ho := ho) π (OfNat.ofNat m) (OfNat.ofNat m) := ⟨_,map_ofNat (flat ho).ring.subtype m,map_ofNat π m⟩

theorem add (hz : Rep (ho := ho) π z a) (hv : Rep (ho := ho) π v b) : Rep (ho := ho) π (z+v) (a+b) := by
  obtain ⟨u,rfl,rfl⟩ := hz
  obtain ⟨w,rfl,rfl⟩ := hv
  exact ⟨u+w,rfl,map_add _ _ _⟩

theorem mul (hz : Rep (ho := ho) π z a) (hv : Rep (ho := ho) π v b) : Rep (ho := ho) π (z*v) (a*b) := by
  obtain ⟨u,rfl,rfl⟩ := hz
  obtain ⟨w,rfl,rfl⟩ := hv
  exact ⟨u*w,rfl,map_mul _ _ _⟩

theorem pow (hz : Rep (ho := ho) π z a) (n : ℕ) : Rep (ho := ho) π (z^n) (a^n) := by
  obtain ⟨u,rfl,rfl⟩ := hz
  exact ⟨u^n,rfl,map_pow _ _ _⟩

theorem neg (hz : Rep (ho := ho) π z a) : Rep (ho := ho) π (-z) (-a) := by
  obtain ⟨u,rfl,rfl⟩ := hz
  exact ⟨-u,rfl,map_neg _ _⟩

theorem sub (hz : Rep (ho := ho) π z a) (hv : Rep (ho := ho) π v b) : Rep (ho := ho) π (z-v) (a-b) := by
  rw [sub_eq_add_neg,sub_eq_add_neg];exact hz.add hv.neg

theorem ge (hz : Rep (ho := ho) π z a) : OrdGe o z 0 := by
  obtain ⟨u,rfl,_⟩ := hz
  exact (flat ho).ring_ge u

theorem unique (hz : Rep (ho := ho) π z a) (hv : Rep (ho := ho) π z b) : a = b := by
  obtain ⟨u,rfl,rfl⟩ := hz
  obtain ⟨v,hv,rfl⟩ := hv
  exact congrArg π (Subtype.ext hv.symm)

variable [Algebra B F] (c : Residue (ho := ho) B π)
include c

theorem small (hz : Rep (ho := ho) π z a) (ha : a = 0) : Higher o z 0 := by
  obtain ⟨u,rfl,rfl⟩ := hz
  exact (c.zero _).mp ha

theorem unit (hz : Rep (ho := ho) π z a) (ha : a ≠ 0) : z ≠ 0 ∧ o z = 0 := by
  have hg := hz.ge
  obtain ⟨u,rfl,rfl⟩ := hz
  have hn : ¬Higher o u.val 0 := fun he => ha ((c.zero _).mpr he)
  obtain ⟨hn,hv⟩ := not_or.mp hn
  exact ⟨hn,le_antisymm (le_of_not_gt hv) (hg.resolve_left hn)⟩

theorem inv (hz : Rep (ho := ho) π z a) (ha : a ≠ 0) : Rep (ho := ho) π z⁻¹ a⁻¹ := by
  obtain ⟨hn,hu⟩ := hz.unit c ha
  let u : (flat ho).ring := ⟨z⁻¹,by trivial,.inr (by rw [ho.inv hn,hu,neg_zero])⟩
  have hh := hz.mul (show Rep (ho := ho) π z⁻¹ (π u) from ⟨u,rfl,rfl⟩)
  rw [mul_inv_cancel₀ hn] at hh
  exact ⟨u,rfl,mul_left_cancel₀ ha ((hh.unique (one (ho := ho) π)).trans (mul_inv_cancel₀ ha).symm)⟩

theorem div (hz : Rep (ho := ho) π z a) (hv : Rep (ho := ho) π v b) (hb : b ≠ 0) : Rep (ho := ho) π (z/v) (a/b) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]
  exact hz.mul (hv.inv c hb)

theorem algebraic (hz : Rep (ho := ho) π z a) : Over B o z ↔ IsAlgebraic B a := by
  obtain ⟨u,rfl,rfl⟩ := hz
  exact c.over _

end Rep

def coords : List ℕ := [4,5,12,40,41,42]

structure Face (π : (flat ho).ring →+* F) (x : ℕ → K) (j : ℕ) (y : ℕ → F) : Prop where
  scale : Scale x o j
  first : ∀ i ∈ weights, Rep (ho := ho) π ((x j)⁻¹*x i) (y i)
  last : Rep (ho := ho) π (((x j)⁻¹)^2*x 42) (y 42)

def chart (y : ℕ → F) (k i : ℕ) := ((y k)⁻¹)^(if i = 42 then 2 else 1)*y i

namespace Face

variable {x : ℕ → K} {j : ℕ} {y : ℕ → F} (f : Face (ho := ho) π x j y)
include f

theorem one : y j = 1 := by
  have hh := f.first j f.scale.index
  rw [inv_mul_cancel₀ f.scale.nz] at hh
  exact hh.unique (Rep.one (ho := ho) π)

variable [Algebra B F] (c : Residue (ho := ho) B π)
include c

theorem moves (m : Moving B o (norm x) (entries x)) :
    ¬∀ i ∈ coords, IsAlgebraic B (y i) := by
  intro ha
  have hs := f.scale
  have he := ho.pow hs.nz 2
  rw [Nat.cast_ofNat] at he
  have hb (i) (hi : i ∈ weights) : OrdGe o (x i^2) (o (x j^2)) := by
    rw [he];simpa only [Nat.cast_ofNat] using ho.ge_pow (hs.bound i hi) 2
  have hg : ∀ u ∈ entries x, OrdGe o u (o (x j^2)) := by
    intro u hu
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hb _ (by decide)
    · exact hb _ (by decide)
    · exact hb _ (by decide)
    · exact hb _ (by decide)
    · exact hb _ (by decide)
    rw [he];exact hs.last
  apply m.varies _ (entry hs.index) (pow_ne_zero _ hs.nz) (by rw [he];linarith [hs.neg]) hg
  have h₁ (i) (hi : i ∈ weights) : Over B o (x i^2/x j^2) := by
    rw [div_eq_inv_mul,← inv_pow,← mul_pow]
    have hh : ∀ i ∈ weights, i ∈ coords := by decide +kernel
    exact (((f.first _ hi).pow 2).algebraic c).mpr ((ha i (hh i hi)).pow 2)
  intro u hu
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl
  · exact h₁ _ (by decide)
  · exact h₁ _ (by decide)
  · exact h₁ _ (by decide)
  · exact h₁ _ (by decide)
  · exact h₁ _ (by decide)
  rw [div_eq_inv_mul,← inv_pow]
  exact (f.last.algebraic c).mpr (ha _ (by decide))

theorem change {k : ℕ} (hk : k ∈ weights) (hn : y k ≠ 0) :
    Face (ho := ho) π x k (chart y k) := by
  have h := f.first k hk
  obtain ⟨hu,hh⟩ := h.unit c hn
  have hs := f.scale
  have h₁ := right_ne_zero_of_mul hu
  rw [ho.mul _ _ (inv_ne_zero hs.nz) h₁,ho.inv hs.nz] at hh
  have h₂ : o (x k) = o (x j) := by linarith
  have hi := h.inv c hn
  refine ⟨⟨hk,h₁,by rw [h₂]; exact hs.neg,by rw [h₂];exact hs.bound,
    by rw [h₂];exact hs.last⟩,?_,?_⟩
  · intro i hmem
    have hm : ∀ i ∈ weights, i ≠ 42 := by decide +kernel
    unfold chart
    rw [ite_eq_right (hm i hmem),pow_one]
    have he := hi.mul (f.first _ hmem)
    rw [mul_inv_rev,inv_inv,← mul_assoc,mul_assoc _ (x j),mul_inv_cancel₀ hs.nz,mul_one] at he
    exact he
  unfold chart
  rw [ite_eq_left rfl]
  have he := (hi.pow 2).mul f.last
  rw [mul_inv_rev,inv_inv,mul_pow,← mul_assoc,mul_assoc _ (x j^2),← mul_pow,
    mul_inv_cancel₀ hs.nz,one_pow,mul_one] at he
  exact he

end Face
end QS.IndependentClock.Slice
