module

public import QS.Proofs.TransverseAlgEscapeRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! Normalize by a parameter of largest pole order among G, dK and K times the normalized y. This
retains the first nonvanishing row when G/K and the normalized y both vanish. -/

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


namespace View

variable {a : View p v L} {ψ : regular a.data.germ →ₐ[ℝ] R}
variable {σ : Reduction ψ (fun _ => (0:R))}
variable {X Y W O G A H B : R}

theorem largest {u r t : F} (v : QS.MixedArc.Place F) (n : u ≠ 0) :
    ∃ c, c ∈ ({u,r,t} : Set F) ∧ c ≠ 0 ∧ v.Bound u (v.ord c) ∧
      v.Bound r (v.ord c) ∧ v.Bound t (v.ord c) := by
  rcases v.cases_bound r (v.ord u) with br|⟨i,hr,h⟩
  · rcases v.cases_bound t (v.ord u) with bt|⟨j,ht,l⟩
    · exact ⟨u,by simp,n,(v.exact_ord n).bound,br,bt⟩
    exact ⟨t,by simp,ht.ne,(v.exact_ord n).bound.mono (by linarith [ht.ord_eq]),
      br.mono (by linarith [ht.ord_eq]),(v.exact_ord ht.ne).bound⟩
  rcases v.cases_bound t i with bt|⟨j,ht,l⟩
  · exact ⟨r,by simp,hr.ne,(v.exact_ord n).bound.mono (by linarith [hr.ord_eq]),
      (v.exact_ord hr.ne).bound,bt.mono hr.ord_eq.le⟩
  exact ⟨t,by simp,ht.ne,(v.exact_ord n).bound.mono (by linarith [ht.ord_eq]),
    hr.bound.mono (by linarith [ht.ord_eq]),(v.exact_ord ht.ne).bound⟩

theorem pick (a : View p v L) {ψ : regular a.data.germ →ₐ[ℝ] R}
    (σ : Reduction ψ (fun _ => (0:R))) :
    ∃ C G B A, C ≠ 0 ∧ Image σ (g/C) G ∧ Image σ (k*d/C) B ∧ Image σ (k*y/C/L) A ∧
      (G ≠ 0 ∨ B ≠ 0 ∨ A ≠ 0) := by
  obtain ⟨c,m,n,h₀,h₁,h₂⟩ := largest (r := k*d) (t := k*y/L) v p.ng
  have f : k*d ∈ curve j k := mul_mem inK (constants p.dd)
  have z : k*y/L ∈ curve j k := div_mem (mul_mem inK p.my) a.ml
  have mc : c ∈ curve j k := by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
    rcases m with rfl|rfl|rfl
    · exact p.mg
    · exact f
    exact z
  have get {u : F} (e : u ∈ curve j k) (l : v.Bound u (v.ord c)) :
      Image σ (u/c) (σ.val (u/c)) :=
    Image.value σ ⟨div_mem e mc,(l.div (v.exact_ord n)).mono (by simp)⟩
  refine ⟨_,_,_,_,n,get p.mg h₀,get f h₁,(get z h₂).replace (div_right_comm _ _ _) rfl,?_⟩
  have nc : σ.val (c/c) ≠ 0 := by rw [div_self n,σ.one]; exact one_ne_zero
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at m
  rcases m with rfl|rfl|rfl
  · exact Or.inl nc
  · exact Or.inr (Or.inl nc)
  exact Or.inr (Or.inr nc)

theorem ordD {C : F} (h : Image σ (k*d/C) B) (n : B ≠ 0) : v.ord C = -1 := by
  have e := unit_of_ne (a := a) h n
  have dc : d ≠ 0 := fun z => e.ne (by rw [z,mul_zero,zero_div])
  have nc : C ≠ 0 := fun z => e.ne (by rw [z,div_zero])
  have i := (((a.data.pole.mul (a.const_exact p.dd dc)).div (v.exact_ord nc))).eq e
  linarith

theorem ordY {C : F} (h : Image σ (k*y/C/L) A) (n : A ≠ 0) :
    y = 1 ∧ v.ord C = -1-v.ord L := by
  have e := unit_of_ne (a := a) h n
  have nc : C ≠ 0 := fun z => e.ne (by rw [z,div_zero,zero_div])
  rcases p.chart with t|t
  · rw [t.1,mul_one] at e
    have i := ((a.data.pole.div (v.exact_ord nc)).div (v.exact_ord a.bn)).eq e
    exact ⟨t.1,by linarith⟩
  exact (e.ne (by rw [t.2.1,mul_zero,zero_div,zero_div])).elim

end View

end Boundary

end

end QS.RankTransverse.V
