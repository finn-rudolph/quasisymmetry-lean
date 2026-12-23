module

public import QS.Proofs.TransverseAlgInterface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Rescale the signed equations once more at curvature infinity. The regular coordinate is x
unless x has a pole. In the latter case use 1/x, with the induced derivation D/x. -/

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


variable {D : F → F} {g d b x y w l L : F}
variable {p : Edge D j k g d b x y w l}

structure View (p : Edge D j k g d b x y w l) (v : QS.MixedArc.Place F) (L : F) : Prop where
  data : Curve v j k ((y-x)/L)
  cd : ∀ a, v.D a = D a/L
  bn : L ≠ 0
  ml : L ∈ curve j k
  select : (y=1 ∧ l=w ∧ L=1 ∧ v.Bound x 0) ∨ (L=x ∧ v.Small (y/L) 0)

theorem Edge.view (p : Edge D j k g d b x y w l) :
    ∃ v L, View p v L := by
  obtain ⟨o,ho,hu,hk⟩ := exists_order_pole p.free
  have real : Over o := ⟨ho,fun a ha => hu _ (IntermediateField.algebraMap_mem _ _)
    ((_root_.map_ne_zero (algebraMap ℝ F)).mpr ha)⟩
  have take (L : F) (n : L ≠ 0) (m : L ∈ curve j k)
      (e : (y=1 ∧ l=w ∧ L=1 ∧ OrdGe o x 0) ∨ (L=x ∧ Higher o (y/L) 0)) :
      ∃ v L, View p v L := by
    let f := fun a => D a/L
    have hd : IsRealDeriv f :=
      ⟨fun a b => by simp only [f,p.der.add,add_div],
       fun a b => by simp only [f,p.der.mul,div_eq_mul_inv]; ring,
       fun t => by simp [f,p.der.const]⟩
    let v := constantsPlace hd (hd.deriv_eq_zero_of_sq_eq_neg_one p.sign) o ho hu
    have select : (y=1 ∧ l=w ∧ L=1 ∧ v.Bound x 0) ∨ (L=x ∧ v.Small (y/L) 0) := by
      rcases e with r|⟨r,h⟩
      · exact Or.inl r
      exact Or.inr ⟨r,(eq_or_ne _ 0).imp_right h.lt⟩
    refine ⟨v,L,⟨real,⟨p.nk,hk⟩,p.sign,?_,div_mem (sub_mem p.my p.mx) m,?_⟩,
      fun _ => rfl,n,m,select⟩
    · change D k/L = _
      rw [p.dk]; ring
    · rw [sub_div]
      rcases select with ⟨r,_,e,t⟩|⟨e,t⟩
      · rw [r,e,div_one,div_one]
        exact v.one.bound.sub t
      rw [← e,div_self n]
      exact t.bound.sub v.one.bound
  rcases p.chart with ⟨a,c⟩|⟨a,c,_⟩
  · by_cases h : OrdGe o x 0
    · exact take _ one_ne_zero (one_mem _) (Or.inl ⟨a,c,rfl,h⟩)
    have n : x ≠ 0 := fun e => h (Or.inl e)
    have nx : o x < 0 := lt_of_not_ge (fun t => h (Or.inr t))
    apply take x n p.mx
    right
    refine ⟨rfl,?_⟩
    rw [a]
    exact ⟨_,by simp [ho.one,nx],OrdGe.of_eq (ho.div one_ne_zero n)⟩
  · exact take x (by rw [a]; norm_num) p.mx
      (Or.inr ⟨rfl,by rw [c,zero_div]; exact Higher.zero _ _⟩)

namespace View

variable (a : View p v L)
include a

theorem q_bound : v.Bound ((y-x)/L) 0 := a.data.bnd

theorem rx : a.data.germ.Reg (x/L) := by
  refine ⟨div_mem p.mx a.ml,?_⟩
  change v.Bound (x/L) 0
  rcases a.select with ⟨_,_,e,t⟩|⟨e,_⟩
  · rwa [e,div_one]
  rw [← e,div_self a.bn]
  exact v.one.bound

theorem ry : a.data.germ.Reg (y/L) := by
  refine ⟨div_mem p.my a.ml,?_⟩
  change v.Bound (y/L) 0
  rcases a.select with ⟨e,_,f,_⟩|⟨_,s⟩
  · rw [e,f,div_one]
    exact v.one.bound
  exact s.bound

theorem const {u : F} (m : u ∈ IntermediateField.adjoin ℝ ({j} : Set F)) :
    v.Bound u 0 := by
  by_cases n : u = 0
  · exact Or.inl n
  exact Or.inr (a.data.over.complex p.sign u m n).ge

theorem const_exact {u : F} (m : u ∈ IntermediateField.adjoin ℝ ({j} : Set F))
    (n : u ≠ 0) : v.Exact u 0 := ⟨n,a.data.over.complex p.sign u m n⟩

theorem small_b : a.data.germ.Van (b/k) :=
  ⟨div_mem (constants p.bd) inK,((a.const p.bd).div a.data.pole).small (by norm_num)⟩

end View

end Boundary

end

end QS.RankTransverse.V
