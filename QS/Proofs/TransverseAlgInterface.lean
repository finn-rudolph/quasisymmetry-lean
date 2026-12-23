module

public import QS.Proofs.TransverseAlgCurve
public import QS.Proofs.TransverseAlgTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Data retained between the pole of p and the place at curvature infinity. At a pole with X
strictly larger than p retain the linear coefficient of Q as well. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField Polynomial

noncomputable section

namespace Boundary

open QS.MixedArc QS.RankMixed.MixedArc Specialize Tilt Equal

universe u
variable {F : Type u} [Field F] [CharZero F] [Algebra ℝ F]
variable {R : Type u} [Field R] [CharZero R] [Algebra ℝ R]
variable {v : QS.MixedArc.Place F} {j k q : F}

structure Edge (D : F → F) (j k g d b x y w l : F) : Prop where
  der : IsRealDeriv D
  sign : j^2 = -1
  free : Transcendental (IntermediateField.adjoin ℝ ({j} : Set F)) k
  ng : g ≠ 0
  mg : g ∈ curve j k
  mx : x ∈ curve j k
  bd : b ∈ IntermediateField.adjoin ℝ ({j} : Set F)
  dd : d ∈ IntermediateField.adjoin ℝ ({j} : Set F)
  dk : D k = 2*(y-x)*k
  dx : D x = x*(x-l)
  chart : (y=1 ∧ l=w) ∨ (x=1 ∧ y=0 ∧ l=1)
  regular : x=0 → 4*D g+2*k ≠ 0
  narrow_mem : y=0 → w ∈ curve j k
  narrow : y=0 → ∃ A, A ∈ curve j k ∧ A ≠ 0 ∧
    D A = -(A/2+(3-d)*k) ∧ D (A*w-3*A/2-(3-d)*k) = 0
  laws : Laws g (k*d) (k*y) (b*y) x y
    (seq D l w 1) (seq D l (D g/g-w) (1/2))

variable {D : F → F} {g d b x y w l : F}

theorem constants : IntermediateField.adjoin ℝ ({j} : Set F) ≤ curve j k := by
  exact (IntermediateField.adjoin.mono _ _ _ (by simp : ({j} : Set F) ⊆ {j,k})).trans
    (le_closure _)

theorem closed_curve (hd : IsRealDeriv D) (hj : j^2 = -1) (hk : D k ∈ curve j k) :
    ∀ a ∈ curve j k, D a ∈ curve j k := by
  let M := QS.RankMixed.MixedArc.coeff j k
  have t : ∀ a ∈ M, D a ∈ curve j k := by
    intro a ha
    apply hd.deriv_mem_of_adjoin_le (le_closure M) _ ha
    intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl|hz
    · rw [hd.deriv_eq_zero_of_sq_eq_neg_one hj]
      exact zero_mem _
    rw [Set.mem_singleton_iff.mp hz]
    exact hk
  exact fun a ma => algebraic_derivatives hd M t ma

namespace Edge

variable (p : Edge D j k g d b x y w l)
include p

theorem nk : k ≠ 0 := p.free.ne_zero

theorem my : y ∈ curve j k := by
  rcases p.chart with t|t
  · rw [t.1]; exact one_mem _
  · rw [t.2.1]; exact zero_mem _

theorem closed : ∀ a ∈ curve j k, D a ∈ curve j k := by
  apply closed_curve p.der p.sign
  rw [p.dk]
  exact mul_mem (mul_mem (ofNat_mem _ 2) (sub_mem p.my p.mx)) inK

theorem constant {a : F} (ha : a ∈ IntermediateField.adjoin ℝ ({j} : Set F)) : D a = 0 := by
  apply p.der.eq_zero_of_mem_adjoin _ ha
  intro t ht
  rw [Set.mem_singleton_iff.mp ht,p.der.deriv_eq_zero_of_sq_eq_neg_one p.sign]

theorem zero (e : x = 0) : y = 1 ∧ l = w := by
  rcases p.chart with r|r
  · exact r
  rw [e] at r
  exact (zero_ne_one r.1).elim

/-- The Euler rate on the face x=0, without dividing by its coefficient. -/
theorem at_zero (e : x = 0) : D ((4*D g+2*k)/k) = -w*((4*D g+2*k)/k) := by
  obtain ⟨a,c⟩ := p.zero e
  have f := p.der
  have d₀ : D k = 2*k := by rw [p.dk,e,a]; ring
  have t := p.laws.Q
  simp only [e,a,c,lawQ,seq,f.add,f.sub,f.mul,f.div p.ng,f.div_ofNat,
    f.natCast,f.zero,f.one,mul_zero,zero_mul,add_zero,zero_add] at t
  rw [f.div p.nk,f.add,f.mul,f.mul (2:F),f.ofNat,f.ofNat,d₀]
  field_simp [p.ng] at t
  field_simp [p.nk]
  apply mul_left_cancel₀ p.ng
  linear_combination t/2

theorem mw : w ∈ curve j k := by
  by_cases e : x = 0
  · let B := (4*D g+2*k)/k
    have n : B ≠ 0 := div_ne_zero (p.regular e) p.nk
    have m : B ∈ curve j k :=
      div_mem (add_mem (mul_mem (ofNat_mem _ 4) (p.closed _ p.mg))
        (mul_mem (ofNat_mem _ 2) inK)) inK
    have h : w = -(D B/B) := by rw [show D B = -w*B from p.at_zero e,
      mul_div_cancel_right₀ _ n,neg_neg]
    rw [h]
    exact neg_mem (div_mem (p.closed _ m) m)
  rcases p.chart with a|a
  · have h : w = x-D x/x := by rw [p.dx,mul_div_cancel_left₀ _ e,a.2,sub_sub_cancel]
    rw [h]
    exact sub_mem p.mx (div_mem (p.closed _ p.mx) p.mx)
  exact p.narrow_mem a.2.1

end Edge

end Boundary

end

end QS.RankTransverse.V
