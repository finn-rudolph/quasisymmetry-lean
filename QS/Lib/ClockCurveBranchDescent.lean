module

public import QS.Lib.ClockCurveExclusionDomain
public import QS.Lib.MomentFieldValuationPole
import QS.Lib.MomentFieldValuationGeneral
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Tactic.Linarith

/-! Separability descent without constructing Puiseux series.
Take one order on an algebraic closure, pull it back along each
embedding and extend each pullback to the ambient Taylor field.
Approximating at all normalized orders suffices to separate any
two conjugates. -/

@[expose] public section

namespace QS.ClockCurve.Curve.Branch

open IntermediateField ActiveClock MomentField TaylorField

noncomputable section

variable {u : Curve} {x : Ser}

def Beyond (u : Curve) (n : ℕ) (x : Ser) : Prop :=
  ∀ w : EndPlace u, w.o u.z = -1 → Higher w.o x n

theorem normalized (u : Curve) : ∃ w : EndPlace u, w.o u.z = -1 := by
  obtain ⟨v,hv⟩ := has_pole u.phase.tr
  exact ⟨⟨v,hv.trans_lt (by decide)⟩,hv⟩

private theorem pull {E K : Type*} [Field E] [Field K] (φ : E →+* K)
    {o : K → ℚ} (ho : IsOrder o) : IsOrder (fun x => o (φ x)) := by
  constructor
  · intro a b ha hb
    rw [map_mul,ho.mul _ _ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)]
  · intro a b ha hb hab
    rw [map_add]
    apply ho.add _ _ ((map_ne_zero _).mpr ha) ((map_ne_zero _).mpr hb)
    rw [← map_add]
    exact (map_ne_zero _).mpr hab

private theorem transport {F : IntermediateField ℂ Ser} (hz : u.z ∈ F)
    {Ω : Type*} [Field Ω] [Algebra F Ω] {o : Ω → ℚ} (ho : IsOrder o)
    (w : EndPlace u) (hw : w.o u.z = -1)
    (he : ∀ a : F, a ≠ 0 → o (algebraMap F Ω a) = w.o a)
    (φ : adjoin F {x} →ₐ[F] Ω) {y : F} {n : ℕ} (hy : Beyond u n (x-y)) :
    Higher o (φ (AdjoinSimple.gen F x)-algebraMap F Ω y) n := by
  let L : IntermediateField F Ser := adjoin F {x}
  obtain ⟨p,hp,hp'⟩ := exists_isOrder_extend_general L.val.toRingHom (pull φ.toRingHom ho)
  have heq (a : L) (ha : a ≠ 0) : p a = o (φ a) := hp' a ha
  have hf (a : F) (ha : a ≠ 0) : p a = w.o a := by
    have hh := heq (algebraMap F L a) ((map_ne_zero _).mpr ha)
    rw [φ.commutes,he a ha] at hh
    exact hh
  have hv : p u.z = -1 := (hf ⟨u.z,hz⟩ (fun h => u.nz (congrArg Subtype.val h))).trans hw
  let v : EndPlace u := ⟨⟨p,hp,fun a ha => (hf ⟨c a,C_mem _ _⟩
    (fun h => (map_ne_zero c).mpr ha (congrArg Subtype.val h))).trans (w.trivial a ha)⟩,
    hv.trans_lt (by decide)⟩
  let b := AdjoinSimple.gen F x - algebraMap F L y
  rw [← φ.commutes,← map_sub]
  change Higher o (φ b) _
  by_cases hn : b = 0
  · exact Or.inl (by rw [hn,map_zero])
  have hh : Higher p (b:Ser) n := hy v hv
  right
  rw [← heq b hn]
  exact hh.resolve_left (fun h => hn (Subtype.ext h))

theorem descend (hm : x ∈ u.E) (hi : ∀ n : ℕ, ∃ y ∈ adjoin ℂ {u.z}, Beyond u n (x-y)) :
    x ∈ adjoin ℂ {u.z} := by
  let F : IntermediateField ℂ Ser := adjoin ℂ {u.z}
  let Ω := AlgebraicClosure F
  have hz : u.z ∈ F := mem_adjoin_simple_self _ _
  have hx : IsIntegral F x := (u.mem_E.mp hm).isIntegral
  obtain ⟨w,hw⟩ := normalized u
  obtain ⟨o,ho,he⟩ := exists_isOrder_extend_general (algebraMap F Ω)
    (pull F.val.toRingHom w.law)
  have hs : Subsingleton (adjoin F {x} →ₐ[F] Ω) := by
    constructor
    intro φ ψ
    apply adjoin_algHom_ext
    rintro a (rfl : a = x)
    change φ (AdjoinSimple.gen F a) = ψ (AdjoinSimple.gen F a)
    apply sub_eq_zero.mp
    by_contra hn
    obtain ⟨n,hL⟩ := exists_nat_gt (o (φ (AdjoinSimple.gen F a)-ψ (AdjoinSimple.gen F a)))
    obtain ⟨y,hy,hh⟩ := hi n
    have hh₁ := transport hz ho w hw he φ (y := ⟨y,hy⟩) hh
    have hh₂ := transport hz ho w hw he ψ (y := ⟨y,hy⟩) hh
    have h₃ := hh₁.sub ho hh₂
    rw [sub_sub_sub_cancel_right] at h₃
    exact hL.not_ge (h₃.resolve_left hn).le
  have hsep : IsSeparable F x := (minpoly.irreducible hx).separable
  have hc := card_algHom_adjoin_integral F (K := Ω) hx hsep (IsAlgClosed.splits _)
  have hd : Nat.card (adjoin F {x} →ₐ[F] Ω) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨hs,Nat.card_pos_iff.mp
      (hc.trans_gt (minpoly.natDegree_pos hx)) |>.1⟩
  have heq : adjoin F {x} = ⊥ := IntermediateField.finrank_eq_one_iff.mp
    ((adjoin.finrank hx).trans (hc.symm.trans hd))
  obtain ⟨b,hb⟩ := IntermediateField.mem_bot.mp (adjoin_simple_eq_bot_iff.mp heq)
  rw [← hb]
  exact b.property

end
end QS.ClockCurve.Curve.Branch
