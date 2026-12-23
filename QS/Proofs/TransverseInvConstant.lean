module

public import QS.Proofs.TransverseInvLocal
public import QS.Data.TransverseInvScaledRows
import QS.Proofs.TransverseInvCorrect
import Mathlib.Tactic.Ring

/-! The fixed-curvature obstruction in any characteristic-zero differential extension of the
reals. If T varies it has a pole. The five polynomial identities forbid this pole without any
hypothesis on the transcendence degree of the orbit. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing PowerSeries

noncomputable section

variable {F : Type*} [Field F] [CharZero F]

theorem Equations.bounded {W : ValuationSubring F} [CharZero (ResidueField W)]
    {d : Params W} {E : W} {A B : F}
    (h : Equations (d.map W.subtype) E.val A B) (he : residue W E = 0) :
    A ∈ W ∧ B ∈ W := by
  obtain ⟨s,x,y,hs,hx,hy,hn⟩ := project W A B
  have hc : projC d E x y s = 0 := by
    apply W.subtype_injective
    rw [map_projC, map_zero]
    change projC _ E.val x.val y.val s.val = 0
    rw [hx, hy, projC_eq, h.c, mul_zero]
  have hm : projM d E x y s = 0 := by
    apply W.subtype_injective
    rw [map_projM, map_zero]
    change projM _ E.val x.val y.val s.val = 0
    rw [hx, hy, projM_eq, h.m, mul_zero]
  have u : IsUnit s := by
    apply (residue_ne_zero_iff_isUnit _).mp
    intro hz
    have c := congrArg (residue W) hc
    have m := congrArg (residue W) hm
    rw [map_projC, hz, he, map_zero] at c
    rw [map_projM, hz, he, map_zero] at m
    obtain ⟨h1,h2⟩ := infinity_residue c m
    rcases hn with rfl|rfl|rfl
    · exact one_ne_zero ((map_one _).symm.trans hz)
    · exact one_ne_zero ((map_one _).symm.trans h1)
    · exact one_ne_zero ((map_one _).symm.trans h2)
  exact ⟨from_project u hx, from_project u hy⟩

variable [Algebra ℝ F] {z : Jet F} {E A B : F}

theorem AtPole.equations (h : AtPole z E A B) : Equations z.params E A B := by
  have c : poleC z.params E A B = 0 := by rw [h.val_C, h.C, mul_zero, mul_zero]
  have m : poleM z.params E A B = 0 := by rw [h.val_M, h.M, mul_zero, mul_zero]
  refine ⟨c,m,?_,?_,?_⟩
  · rw [h.der_C, c, h.rule.zero, mul_zero]
  · rw [h.der_M, m, h.rule.zero, mul_zero]
  · rw [h.val_N, h.N, mul_zero, mul_zero]

theorem Correct.lift_params (h : Correct z) (hk : z.D z.K = 0)
    (W : ValuationSubring F) (hW : ∀ x, z.D x = 0 → x ∈ W) :
    ∃ d : Params W, d.map W.subtype = z.params ∧ d.K * d.r = 1 := by
  let c (x : ℝ) : W := ⟨_,hW _ (h.der.const x)⟩
  refine ⟨⟨⟨_,hW _ hk⟩, ⟨_,hW _ (h.fixed_r hk)⟩, c z.c.I, c z.c.P, c z.c.e, c z.c.j,
    c z.c.P₁, c z.c.A₁, c (z.c.higher 4 0), c (z.c.higher 3 1), c (z.c.higher 2 2),
    c (z.c.higher 1 3), c (z.c.higher 0 4), c (z.c.higher 5 0), c (z.c.higher 4 1),
    c (z.c.higher 3 2), c (z.c.higher 2 3), c (z.c.higher 1 4), c (z.c.higher 0 5)⟩,rfl,?_⟩
  exact Subtype.ext h.unit

theorem Correct.constant (h : Correct z) (hk : z.D z.K = 0) : z.D z.T = 0 := by
  by_contra hn
  have ht : z.T ≠ 0 := fun e => hn (by rw [e,h.der.zero])
  obtain ⟨W,u,hu,hne,h0,hW⟩ := pole h.der hn
  letI : CharZero (ResidueField W) := residueCharZero h.der hW
  let x := u.val * z.X
  let y := u.val ^ 2 * z.D z.T
  have p : AtPole z u.val x y := ⟨h,hk,hu.symm ▸ inv_mul_cancel₀ ht,rfl,rfl⟩
  obtain ⟨d,hd,hunit⟩ := h.lift_params hk W hW
  have q := p.equations
  rw [← hd] at q
  obtain ⟨hx,hy⟩ := q.bounded h0
  have w : Equations d u ⟨x,hx⟩ ⟨y,hy⟩ :=
    Equations.restrict W.subtype W.subtype_injective q
  exact w.impossible (residue W) (fun a => (residue_ne_zero_iff_isUnit a).mp)
    hne h0 hunit

theorem formalConstant : FormalConstant := by
  intro z h hk
  letI : CharZero (LaurentSeries ℂ) := charZero_of_injective_algebraMap
    (algebraMap ℝ (LaurentSeries ℂ)).injective
  have hK : (complexJet z).D (complexJet z).K = 0 := by
    rw [← (maps_complex h.diff).K, ← (maps_complex h.diff).D, hk, map_zero]
  have he := h.correct.constant hK
  rw [← (maps_complex h.diff).T, ← (maps_complex h.diff).D] at he
  exact not_ne_iff.mp (fun hn => QS.TaylorField.realToLaurent_ne_zero hn he)

end

end QS.RankTransverse.V
