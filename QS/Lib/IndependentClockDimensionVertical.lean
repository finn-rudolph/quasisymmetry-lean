module

public import QS.Lib.IndependentClockDimensionVerticalLevel
public import QS.Lib.IndependentClockDimensionThin
public import QS.Lib.IndependentClockDimensionFamilies

/-! Exclusion of the moving vertical family. A nonzero normal
coordinate survives in the differential quotient. The three
differentiated rows make all three coordinates vanish. -/

public section

namespace QS.IndependentClock.Vertical

open ActiveClock ActiveClock.Polar MomentField Jets Shell

variable {K : Type*} [Field K] [Algebra ℝ K] [CharZero K] {B : IntermediateField ℝ K}
  {o : K → ℚ} {D : Derivation ℤ K K} {x : ℕ → K}

omit [CharZero K] in
private theorem unit (w : Site B o D x 40) (v : Slice.Vertical B o x)
    {Δ : Derivation ℤ K K} {b s : controlled w.pole.order Δ}
    (hb : b.val = Slice.ratio x 40 41) (hs : s.val = Slice.second x 40) :
    IsUnit (minor b s) := by
  let ho := w.pole.order
  let p := Slice.flat ho
  have c : Disk.Center p B := ⟨le_top,w.pole.unit⟩
  obtain ⟨F,_,π,_,_,hk,_⟩ := p.residue
  let := (π.comp c.lift).toAlgebra
  let := charZero_of_injective_ringHom (π.comp c.lift).injective
  have hr : controlled ho Δ ≤ p.ring := fun z hz => ⟨by trivial,Control.bound (D := Δ) hz⟩
  let i := Subring.inclusion hr
  let g := π.comp i
  have hg : ∀ u, g u = 0 ↔ Higher o u.val 0 := fun u => hk (i u)
  have ht : Transcendental B (g b) := by
    intro h
    apply v.varies
    rw [← hb]
    exact (Slice.over_iff ho c π rfl hk (i b)).mpr h
  have hq : g (s^2+4) = 0 := by
    apply (hg _).mpr
    rw [Subring.coe_add,Subring.coe_pow,hs,
      show (4:controlled ho Δ).val = (4:K) from map_ofNat (controlled ho Δ).subtype 4]
    exact v.jet
  rw [map_add,map_pow,map_ofNat] at hq
  rw [controlled_unit,← hg,minor_map]
  exact minor_ne ht (eq_neg_of_add_eq_zero_left hq)

theorem exclude (w : Site B o D x 40) (v : Slice.Vertical B o x) : False := by
  let e := (x 40)⁻¹
  let Δ := e • D
  let ho := w.pole.order
  let R := controlled ho Δ
  have hx : point e x 4 = Slice.ratio x 40 4 := by simp [point,order,Pole.up,grade,Slice.ratio,e]
  have hp : point e x 5 = Slice.ratio x 40 5 := by simp [point,order,Pole.up,grade,Slice.ratio,e]
  have hv : point e x 12 = Slice.ratio x 40 12 := by simp [point,order,Pole.up,grade,Slice.ratio,e]
  obtain ⟨r,hr,he',l₁,l₂,l₃,hu⟩ := levels w (e := e) rfl (hx.symm ▸ v.tilt)
    (hp.symm ▸ v.p) (hv.symm ▸ v.y)
  obtain ⟨he,hd,hq⟩ := w.control (e := e) rfl
  let z : R := ⟨e,he⟩
  let m : R := ⟨D e,hd⟩
  obtain ⟨y,hy⟩ := lift_of (e := z) hq
  obtain ⟨δ,hδ⟩ := cut_deriv ho Δ r
  let φ := cut ho Δ r
  have hz : Vanish Δ o (y 43).val := by
    rw [hy 43 (by decide),point,show order 43 = 0 by decide,pow_zero,one_mul]
    exact (w.vanish (e := e) rfl).2
  have ha : φ (y 40) = 1 := by
    have h₀ : y 40 = 1 := by
      apply Subtype.ext
      rw [hy 40 (by decide),point,show order 40 = 1 by decide,pow_one]
      exact inv_mul_cancel₀ w.scale.nz
    rw [h₀,map_one]
  have hl₁ : Level Δ o r (y 4).val := by rw [hy 4 (by decide)];exact l₁
  have hl₂ : Level Δ o r (y 5).val := by rw [hy 5 (by decide)];exact l₂
  have hl₃ : Level Δ o r (y 12).val := by rw [hy 12 (by decide)];exact l₃
  have hk : Kill φ z y :=
    ⟨(cut_zero ho Δ r z).mpr he',cut_product ho Δ r _ _ hz hl₁,
      cut_product ho Δ r _ _ hz hl₂,cut_product ho Δ r _ _ hz hl₃⟩
  have h : Project D z x y φ δ m := by
    refine ⟨w.orbit,hy,hk,cut_numeric ho Δ r w.integer,rfl,?_⟩
    intro a b hb
    exact (hδ a).trans (congrArg φ (Subtype.ext hb))
  have ht : Thin (φ (y 4)) (φ (y 5)) (φ (y 12)) := by
    refine ⟨?_,?_,?_,cut_product ho Δ r _ _ (hl₁.small hr) hl₂,
      cut_product ho Δ r _ _ (hl₁.small hr) hl₃,cut_product ho Δ r _ _ (hl₂.small hr) hl₃⟩
    · rw [sq];exact cut_product ho Δ r _ _ (hl₁.small hr) hl₁
    · rw [sq];exact cut_product ho Δ r _ _ (hl₂.small hr) hl₂
    rw [sq];exact cut_product ho Δ r _ _ (hl₃.small hr) hl₃
  have hi := unit w v (Δ := Δ) (b := y 41) (s := y 42)
    (by rw [hy 41 (by decide),point,show order 41 = 1 by decide,pow_one];rfl)
    (hy 42 (by decide))
  have hi' := hi.map φ
  rw [minor_map] at hi'
  obtain ⟨h₁,h₂,h₃⟩ := (linearize h.system ha h.num ht).vanish hi'
  apply hu
  have aux (j : ℕ) (hj : j ∈ quadState) (h₀ : (φ ∘ y) j = 0) :
      Higher o (point e x j) r := by
    have h₄ : Above Δ o r (y j).val := (cut_zero ho Δ r _).mp h₀
    rw [hy j hj] at h₄
    exact h₄ 0
  exact ⟨aux _ (by decide) h₁,aux _ (by decide) h₂,aux _ (by decide) h₃⟩

end QS.IndependentClock.Vertical
