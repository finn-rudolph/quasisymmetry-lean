module

public import QS.Data.TransverseInvResonance
public import QS.Proofs.TransverseInvSingle
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The four remaining linear tests when both signed components have been retained at the resonant
place. -/

@[expose] public section

namespace QS.RankTransverse.V

open QS.MomentField IsLocalRing

noncomputable section

structure SignedRows {R : Type*} [CommRing R] (d : Params R) (f : Frame R) : Prop where
  Q : f.V*signedFrontQ d f + f.U*signedBaseQ d f = 0
  C : f.V*signedFrontC d f + f.U*signedBaseC d f = 0
  M : f.V*signedFrontM d f + f.U*signedBaseM d f = 0
  N : f.V*signedFrontN d f + f.U*signedBaseN d f = 0

theorem SignedRows.map {R S : Type*} [CommRing R] [CommRing S] {d : Params R} {f : Frame R}
    (h : SignedRows d f) (φ : R →+* S) : SignedRows (d.map φ) (f.map φ) := by
  constructor
  · have e := congrArg φ h.Q
    rw [map_add,map_mul,map_mul,map_signedFrontQ,map_signedBaseQ,map_zero] at e
    exact e
  · have e := congrArg φ h.C
    rw [map_add,map_mul,map_mul,map_signedFrontC,map_signedBaseC,map_zero] at e
    exact e
  · have e := congrArg φ h.M
    rw [map_add,map_mul,map_mul,map_signedFrontM,map_signedBaseM,map_zero] at e
    exact e
  · have e := congrArg φ h.N
    rw [map_add,map_mul,map_mul,map_signedFrontN,map_signedBaseN,map_zero] at e
    exact e

theorem SignedRows.restrict {R S : Type*} [CommRing R] [CommRing S] {d : Params R} {f : Frame R}
    (φ : R →+* S) (i : Function.Injective φ) (h : SignedRows (d.map φ) (f.map φ)) :
    SignedRows d f := by
  constructor
  · apply i
    rw [map_add,map_mul,map_mul,map_signedFrontQ,map_signedBaseQ,map_zero]
    exact h.Q
  · apply i
    rw [map_add,map_mul,map_mul,map_signedFrontC,map_signedBaseC,map_zero]
    exact h.C
  · apply i
    rw [map_add,map_mul,map_mul,map_signedFrontM,map_signedBaseM,map_zero]
    exact h.M
  · apply i
    rw [map_add,map_mul,map_mul,map_signedFrontN,map_signedBaseN,map_zero]
    exact h.N

variable {L : Type*} [Field L] [CharZero L] {f : Frame L} {d : Params L} {θ g : ℚ}

theorem signed_linear (k m b v : L)
    (q : -8*v + 4*m + b - 4*k = 0)
    (c : 152*v + 8*m - 3*b + 7*k = 0)
    (a : 1754*v + 32*m - 40*b + 130*k = 0)
    (n : -17864*v - 716*m - 335*b + 1220*k = 0) : k = 0 := by
  have h : 1026*v+90*k = 0 := by linear_combination 5*a + 56*q - 48*c
  have w : -124740*v = 0 := by linear_combination 5*n - 10*a + 1095*q - 60*c
  linear_combination h / 90 + (1026 / (124740*90))*w

theorem SignedRows.absurd (r : SignedRows d f) (h : Initial f (-θ) g θ)
    (unit : d.K*d.r = 1) (u : f.U = -(θ:L)) (x : f.Z = 1)
    (sm : g = 0 ∨ f.V = 0) (p : 0 < θ) : False := by
  have un : f.U ≠ 0 := by rw [u]; exact neg_ne_zero.mpr (Rat.cast_ne_zero.mpr p.ne')
  have j : f.I ≠ 0 := by
    intro i
    have e := h.I
    simp [i] at e
  have a := right_ne_zero_of_mul_eq_one unit
  have bQ := (h.value_Q u x sm d unit).symm.trans r.Q
  have rQ : initialQ d f = 0 :=
    (mul_eq_zero.mp bQ).resolve_left (by exact pow_ne_zero _ un)
  have bC := (h.value_C u x sm d unit).symm.trans r.C
  have rC : initialC d f = 0 :=
    (mul_eq_zero.mp bC).resolve_left (by (repeat' apply mul_ne_zero) <;> first | exact j | exact a | exact pow_ne_zero _ un | norm_num)
  have bM := (h.value_M u x sm d unit).symm.trans r.M
  have rM : initialM d f = 0 :=
    (mul_eq_zero.mp bM).resolve_left (by (repeat' apply mul_ne_zero) <;> first | exact j | exact a | exact pow_ne_zero _ un | norm_num)
  have bN := (h.value_N u x sm d unit).symm.trans r.N
  have rN : initialN d f = 0 :=
    (mul_eq_zero.mp bN).resolve_left (by (repeat' apply mul_ne_zero) <;> first | exact j | exact a | exact pow_ne_zero _ un | norm_num)
  rw [initialQ] at rQ
  rw [initialC] at rC
  rw [initialM] at rM
  rw [initialN] at rN
  apply left_ne_zero_of_mul_eq_one unit
  apply signed_linear d.K (d.I^2-f.I*d.j) ((2-d.e)*d.K) f.V
  · linear_combination rQ
  · linear_combination rC
  · linear_combination rM
  · linear_combination rN

variable {F : Type*} [Field F] [CharZero F] [Algebra ℝ F] {o : F → ℚ}
variable {z : Jet F} {J u : F} {σ : ℚ}

theorem Resonant.absurd (h : Resonant z o J u θ σ) (hq : z.Q = 0) (hc : z.C = 0)
    (hm : z.M = 0) (hn : z.N = 0) : False := by
  let v := h.over
  letI : CharZero (ResidueField v.W) := v.char
  have a := h.regular hq hc hn
  obtain ⟨i,w⟩ := h.signed a h.velocity.1 (by rw [h.velocity.2]; exact neg_neg_of_pos h.pos)
  obtain ⟨d,hd,_⟩ := h.params h.fixed
  obtain ⟨s,hs,l⟩ := h.frame w (by rw [h.velocity.2]; linarith)
    (by rw [h.velocity.2]; exact OrdGe.of_eq h.tilt)
  have b : SignedRows d s := by
    apply SignedRows.restrict v.W.subtype v.W.subtype_injective
    rw [hd,hs]
    exact ⟨w.val_Q h.flow u⁻¹ hq,w.val_C h.flow u⁻¹ hc,w.val_M h.flow u⁻¹ hm,w.val_N h.flow u⁻¹ hn⟩
  rw [h.velocity.2] at l
  refine (b.map (residue v.W)).absurd l ?_ ?_ ?_ ?_ h.pos
  · have dr : d.K*d.r = 1 := by
      apply v.W.subtype_injective
      rw [map_mul,map_one]
      have e := congrArg (fun m => Params.K m*Params.r m) hd
      exact e.trans h.flow.unit
    change residue v.W d.K * residue v.W d.r = 1
    rw [← map_mul,dr,map_one]
  · have e : s.U.val = u⁻¹*z.p := congrArg Frame.U hs
    rw [← Rat.cast_neg]
    change residue v.W s.U = _
    apply v.red_rat
    rw [e]
    exact h.p_near (h.double hq hc)
  · have e : s.Z.val = z.p⁻¹*z.X := congrArg Frame.Z hs
    have q := h.relative.divide v w.p
    rw [h.velocity.2,sub_self,sub_div,div_self w.p,div_eq_inv_mul] at q
    have r : residue v.W (1-s.Z) = 0 := v.red_pos (by
      change Higher o (1-s.Z.val) 0
      rw [e]
      exact q)
    rw [map_sub,map_one,sub_eq_zero] at r
    exact r.symm
  · rcases w.regular.eq_or_lt with e|e
    · exact Or.inl e.symm
    · right
      have t : s.V.val = z.p*z.minus i := congrArg Frame.V hs
      change residue v.W s.V = 0
      exact v.red_pos ⟨_,e,OrdGe.of_eq (by rw [t]; exact w.orderV v u⁻¹)⟩

end

end QS.RankTransverse.V
