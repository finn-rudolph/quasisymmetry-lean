module

public import QS.Proofs.AlgFastBranchGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The angular curve reaches the fast point. The argument is algebraic
even when the normalization of the curve ramifies at Y = -4. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch.Graph

noncomputable section

variable {K : Type} [Field K] [Algebra ℂ K] (g : Graph K)

/-- Chart at infinity in t. The derivation is multiplied by t⁻². -/
private theorem reciprocal {h l : K} (ht : h*g.t = 1) (hb : l = g.b*h) :
    16*(l-2)^2 = 3*g.y^2+16*g.y+32-2*(g.y+4)^2*h^2 ∧
    (h^2 • g.D) h = (-16*l*(1-h^2))*h ∧
    (h^2 • g.D) l = h^2*((8*g.y-32)*l+16*l^2-(g.y^2+16*g.y)) := by
  have hd := congrArg g.D ht
  rw [g.D.leibniz,g.dt,g.D.map_one_eq_zero,smul_eq_mul,smul_eq_mul] at hd
  have hdh : g.D h = -16*g.b*(1-h^2) := by
    linear_combination h*hd - (16*g.b*(h*g.t+1)+g.D h)*ht
  subst l
  refine ⟨?_,?_,?_⟩
  · linear_combination h^2*g.conic +
      (64*g.b*h+(-64+3*g.y^2+16*g.y+32)*(h*g.t+1))*ht
  · rw [smul_apply,smul_eq_mul,hdh]
    ring
  rw [smul_apply,smul_eq_mul,g.D.leibniz,hdh,g.db,smul_eq_mul,smul_eq_mul]
  linear_combination h^2*(16*g.b^2-(g.y^2+16*g.y))*ht

private theorem at_infinity (hne : g.y + 4 ≠ 0) {h l : K}
    (ht : h*g.t = 1) (hb : l = g.b*h)
    (χ : Triple.ring g.y h l →ₐ[ℂ] ℂ)
    (hy : χ (Triple.Y g.y h l) = -4) (hh : χ (Triple.T g.y h l) = 0) : False := by
  let Y := Triple.Y g.y h l
  let H := Triple.T g.y h l
  let L := Triple.B g.y h l
  obtain ⟨he,hdh,hdl⟩ := g.reciprocal ht hb
  have hE : 16*(L-2)^2 = 3*Y^2+16*Y+32-2*(Y+4)^2*H^2 := Subtype.ext he
  have hc : χ L ≠ 0 := by
    intro hz
    have eq := congrArg χ hE
    change χ Y = -4 at hy
    change χ H = 0 at hh
    simp only [map_add,map_mul,map_sub,map_ofNat,map_pow,hy,hh,hz] at eq
    norm_num at eq
  obtain ⟨δ,dy,dh,dl⟩ := Triple.acts g.y h l (h^2 • g.D)
    ((H^2*(8*Y))*(Y+4)) ((-16*L*(1-H^2))*H)
    (H^2*((8*Y-32)*L+16*L^2-(Y^2+16*Y))) (by
      change h^2*g.D g.y = h^2*(8*g.y)*(g.y+4)
      rw [g.dy,← mul_assoc]) hdh hdl
  change χ Y = -4 at hy
  change χ H = 0 at hh
  have hz : ∀ x, χ (δ x) = 0 := by
    apply Triple.stationary _ _ _ δ χ
    · rw [dy,map_mul,map_mul,map_pow,hh]; ring
    · rw [dh,map_mul,hh,mul_zero]
    · rw [dl,map_mul,map_pow,hh]; ring
  have hh' : h ≠ 0 := by rintro rfl; simp at ht
  apply separate_absurd g.degree δ χ hz (x := Y+4) (y := H)
    (a := H^2*(8*Y)) (b := -16*L*(1-H^2)) hne hh' (by rw [map_add,map_ofNat,hy,neg_add_cancel])
    hh _ dh
  · simp only [map_mul,map_pow,map_sub,map_one,map_neg,map_ofNat,hh]
    norm_num
    exact separate_zero (by simp [hc])
  rw [map_add,show δ 4 = 0 from δ.map_natCast 4,add_zero]
  exact dy

private theorem bounded_b {V : ValuationSubring K} (hc : ∀ c : ℂ, V.valuation (algebraMap ℂ K c) ≤ 1)
    {b t : K} (ht : t ∈ V) (h : 16*(b-2*t)^2 ∈ V) : b ∈ V := by
  have he : V.valuation 16 = 1 := by
    simpa only [map_ofNat] using Spectrum.val_const V.valuation hc (by norm_num : (16:ℂ) ≠ 0)
  have hb := (V.valuation_le_one_iff _).mpr h
  rw [map_mul,he,one_mul,map_pow] at hb
  have hh : V.valuation (b-2*t) ≤ 1 := by
    by_contra! hlt
    exact (one_lt_pow₀ hlt (by decide : (2:ℕ) ≠ 0)).not_ge hb
  simpa using add_mem ((V.valuation_le_one_iff _).mp hh) (mul_mem (ofNat_mem _ 2) ht)

private theorem finite_t (hne : g.y + 4 ≠ 0) (V : ValuationSubring K)
    (hc : ∀ c : ℂ, V.valuation (algebraMap ℂ K c) ≤ 1) (hy : V.valuation (g.y+4) < 1)
    (hy' : g.y ∈ V) : g.t ∈ V := by
  by_contra ht
  have ht' : 1 < V.valuation g.t := lt_of_not_ge (mt (V.valuation_le_one_iff _).mp ht)
  let h := g.t⁻¹
  let l := g.b*h
  have hsmall : V.valuation h < 1 := by
    unfold h
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ ht'
  have hh : h ∈ V := (V.valuation_le_one_iff _).mp hsmall.le
  have ht0 : h*g.t = 1 := inv_mul_cancel₀ (fun e => ht (e.symm ▸ V.zero_mem))
  have hl : l ∈ V := by
    apply bounded_b hc (t := 1) V.one_mem
    rw [mul_one,(g.reciprocal ht0 (show l = _ from rfl)).1]
    exact sub_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hy' _))
      (mul_mem (ofNat_mem _ 16) hy')) (ofNat_mem _ 32))
      (mul_mem (mul_mem (ofNat_mem _ 2) (pow_mem (add_mem hy' (ofNat_mem _ 4)) _))
        (pow_mem hh _))
  obtain ⟨χ,hχ⟩ := Triple.specialize g.y h l V.valuation hc ((V.valuation_le_one_iff _).mpr hy')
    hsmall.le ((V.valuation_le_one_iff _).mpr hl)
  apply g.at_infinity hne ht0 (show l = _ from rfl) χ _ (hχ _ hsmall)
  have he := hχ (Triple.Y g.y h l + 4) hy
  rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at he
  exact he

/-- A complex point on the closure of the angular curve. -/
theorem endpoint : ∃ χ : g.R →ₐ[ℂ] ℂ, χ g.Y = -4 ∧ χ g.T = 0 ∧ χ g.B = 0 := by
  have hv : ∃ V : ValuationSubring K, (∀ c : ℂ, V.valuation (algebraMap ℂ K c) ≤ 1) ∧
      g.y ∈ V ∧ g.t ∈ V ∧ (g.y = -4 ∧ V.valuation g.t < 1 ∨
        g.y+4 ≠ 0 ∧ V.valuation (g.y+4) < 1) := by
    rcases g.base with h|h
    · obtain ⟨V,hc,ht⟩ := over_zero g.moves
      exact ⟨V,hc,by rw [h]; exact neg_mem (ofNat_mem _ 4),
        (V.valuation_le_one_iff _).mp ht.le,.inl ⟨h,ht⟩⟩
    obtain ⟨V,hc,hy⟩ := over_zero h
    have hy' : g.y ∈ V := by
      simpa using sub_mem ((V.valuation_le_one_iff _).mp hy.le) (ofNat_mem _ 4)
    exact ⟨V,hc,hy',g.finite_t h.ne_zero V hc hy hy',.inr ⟨h.ne_zero,hy⟩⟩
  obtain ⟨V,hc,hy,ht,hv⟩ := hv
  have hb : g.b ∈ V := by
    apply bounded_b hc ht
    rw [g.conic]
    exact sub_mem (mul_mem (add_mem (add_mem (mul_mem (ofNat_mem _ 3) (pow_mem hy _))
      (mul_mem (ofNat_mem _ 16) hy)) (ofNat_mem _ 32)) (pow_mem ht _))
      (mul_mem (ofNat_mem _ 2) (pow_mem (add_mem hy (ofNat_mem _ 4)) _))
  obtain ⟨χ,hχ⟩ := Triple.specialize g.y g.t g.b V.valuation hc
    ((V.valuation_le_one_iff _).mpr hy) ((V.valuation_le_one_iff _).mpr ht)
    ((V.valuation_le_one_iff _).mpr hb)
  have hYT : χ g.Y = -4 ∧ χ g.T = 0 := by
    rcases hv with ⟨h,h'⟩|⟨h,h'⟩
    · exact ⟨by rw [show g.Y = -4 from Subtype.ext h,map_neg,map_ofNat],hχ _ h'⟩
    have he := hχ (g.Y+4) h'
    rw [map_add,map_ofNat,add_eq_zero_iff_eq_neg] at he
    exact ⟨he,g.finite_limit χ he h⟩
  refine ⟨χ,hYT.1,hYT.2,?_⟩
  have he := congrArg χ g.relation
  simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,hYT.1,hYT.2] at he
  norm_num at he
  exact he

end

end QS.ParticularAlg.Fast.Branch.Graph
