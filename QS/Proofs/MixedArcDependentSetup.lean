module

public import QS.Proofs.MixedArcAffine
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Angular coordinates over ℂ(w) when G is algebraic.
The derivation d is D/x, so dw = 2w. Write m = μ x. For μ ≠ 0 the drift
and energy give x' = A + B y + C y², y y' = x(R - B y - C y²).
Multiplying the undivided spin by y makes it quadratic in y. -/

@[expose] public section

namespace QS.RankMixed.MixedArc

open QS.RankOne QS.MomentField QS.MixedArc

noncomputable section

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]

variable {D : K → K} {I w iw m f x y : K} {c : Profile}

/-- The derivative along w, normalized to d w = 2 w. -/
def radial (D : K → K) (x a : K) : K := D a / x

theorem radial_deriv (hD : IsRealDeriv D) (x : K) : IsRealDeriv (radial D x) := by
  constructor
  · intro a b; simp only [radial, hD.add, add_div]
  · intro a b; simp only [radial, hD.mul]; ring
  · intro r; simp only [radial, hD.const, zero_div]

theorem radial_closed (hC : IsComplexConstants D I) (hdw : D w = 2*w*x) (hx : x ≠ 0) :
    ∀ a ∈ closure (coeff I w), radial D x a ∈ closure (coeff I w) := by
  let d := radial D x
  have hc : IsComplexConstants d I := by
    refine ⟨radial_deriv hC.deriv x, hC.I_sq, ?_, ?_⟩
    · simp only [d, radial, hC.deriv_I, zero_div]
    · intro a ha
      exact hC.const _ ((div_eq_zero_iff.mp ha).resolve_right hx)
  have hi : I ∈ closure (coeff I w) :=
    le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hw : w ∈ closure (coeff I w) :=
    le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hd : d w ∈ closure (coeff I w) := by
    rw [show d w = 2*w by simp [d, radial, hdw, hx]]
    exact mul_mem (ofNat_mem _ 2) hw
  exact deriv_field hc hi hw hd (fun _ h => in_closure.mp h)

theorem ratio_mem (hC : IsComplexConstants D I) (h : IsMovingArc D c w iw m f x y)
    (he : c.e ≠ 0) (hx : x ≠ 0) (hg : x^2+y^2 ∈ closure (coeff I w)) :
    m/x ∈ closure (coeff I w) := by
  let L := closure (coeff I w)
  have hd := radial_closed hC h.dw hx _ hg
  have hw : w ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have h₀ := left_ne_zero_of_mul_eq_one h.inv
  have he' := (map_ne_zero_iff _ (algebraMap ℝ K).injective).mpr he
  rw [show m/x = (-2 * radial D x (x^2+y^2)/w - 1) / algebraMap ℝ K c.e by
    rw [radial, norm_deriv hC.deriv h]
    field_simp
    ring]
  exact div_mem (sub_mem (div_mem (mul_mem (neg_mem (ofNat_mem _ 2)) hd) hw)
    (one_mem _)) (L.algebraMap_mem _)

/-- The auxiliary coefficients, algebraic over ℂ(w), are kept as variables to
make the two angular comparisons independent of their formulas. -/
structure Angle (L : IntermediateField ℝ K) (D d : K → K) (c : Profile)
    (w iw m f x y G μ A B C R U V : K) : Prop where
  arc : IsMovingArc D c w iw m f x y
  hd : IsRealDeriv D
  hd' : IsRealDeriv d
  scale : ∀ z, D z = x * d z
  closed : ∀ z ∈ L, d z ∈ L
  wL : w ∈ L
  memG : G ∈ L
  μL : μ ∈ L
  memA : A ∈ L
  memB : B ∈ L
  memC : C ∈ L
  memR : R ∈ L
  memU : U ∈ L
  memV : V ∈ L
  G0 : G ≠ 0
  μ0 : μ ≠ 0
  mu_eq : m = μ*x
  norm : x^2 + y^2 = G
  dw : d w = 2*w
  dG : d G = -(w*(1 + algebraMap ℝ K c.e * μ))/2
  dμ : d μ = C*μ
  RA : R = d G/2 - μ⁻¹ + C*G
  V_eq : V = 2*G + w/4 - G*C - d G/2
  dx : D x = A + B*y + C*y^2
  dy : y*D y = x*(R-B*y-C*y^2)
  spin : y*fS D w x y = G*R + U*y + V*y^2

theorem angle_exists (hC : IsComplexConstants D I) (h : IsMovingArc D c w iw m f x y)
    (he : c.e ≠ 0) (hx : x ≠ 0) (hm : m ≠ 0) (hg0 : x^2+y^2 ≠ 0)
    (hg : x^2+y^2 ∈ closure (coeff I w)) :
    ∃ A B C R U V, Angle (closure (coeff I w)) D (radial D x) c
      w iw m f x y (x^2+y^2) (m/x) A B C R U V := by
  let d := radial D x
  let L := closure (coeff I w)
  let G := x^2+y^2
  let μ := m/x
  have hw : w ∈ L := le_closure _ (IntermediateField.subset_adjoin ℝ _ (by simp))
  have hc := radial_closed hC h.dw hx
  have hμ : μ ∈ L := ratio_mem hC h he hx hg
  have hD := hC.deriv
  have hw0 := left_ne_zero_of_mul_eq_one h.inv
  have hμ0 : μ ≠ 0 := div_ne_zero hm hx
  have hs (z : K) : D z = x * d z := by unfold d radial; field_simp
  have hm' : m = μ*x := (div_mul_cancel₀ _ hx).symm
  let C := d μ / μ
  let A := μ⁻¹ - C*G
  let B := 2/(w*μ)
  let R := d G/2 - μ⁻¹ + C*G
  let U := -(G*B)
  let V := 2*G + w/4 - G*C - d G/2
  have hCl : C ∈ L := div_mem (hc _ hμ) hμ
  have hBl : B ∈ L := div_mem (ofNat_mem _ 2) (mul_mem hw hμ)
  have hAl : A ∈ L := sub_mem (inv_mem hμ) (mul_mem hCl hg)
  have hRl : R ∈ L := add_mem (sub_mem (div_mem (hc _ hg) (ofNat_mem _ 2)) (inv_mem hμ))
    (mul_mem hCl hg)
  have hVl : V ∈ L := sub_mem (sub_mem (add_mem (mul_mem (ofNat_mem _ 2) hg)
    (div_mem hw (ofNat_mem _ 4))) (mul_mem hg hCl)) (div_mem (hc _ hg) (ofNat_mem _ 2))
  have hmu : d μ = C*μ := (div_mul_cancel₀ _ hμ0).symm
  have hdx : D x = A + B*y + C*y^2 := by
    have h' := h.dm
    rw [hm', hD.mul, hs μ, hmu, eq_inv_of_mul_eq_one_right h.inv] at h'
    unfold A B G
    field_simp at h' ⊢
    linear_combination h'
  have hdy : y*D y = x*(R - B*y - C*y^2) := by
    have h' := hs G
    rw [show D G = 2*x*D x + 2*y*D y by simp only [G, hD.add, hD.sq], hdx] at h'
    unfold R
    unfold A at h'
    linear_combination h'/2
  refine ⟨A, B, C, R, U, V, h, hD, radial_deriv hD x, hs, hc, hw, hg, hμ, hAl, hBl, hCl,
    hRl, neg_mem (mul_mem hg hBl), hVl, hg0, hμ0, hm', rfl, ?_, ?_, hmu, rfl, rfl, hdx, hdy, ?_⟩
  · simp [radial, h.dw, hx]
  · change D (x^2+y^2) / x = _
    rw [norm_deriv hD h, hm']
    field_simp
  · simp only [fS, fE, fG, map_inv₀, map_ofNat, hdx]
    unfold A U V
    have heq : x^2+y^2-G = 0 := sub_self _
    have hr : R = d G/2 - μ⁻¹ + C*G := rfl
    linear_combination x * hdy + (R-B*y-C*y^2 + 2*y^2) * heq - y^2 * hr

end
end QS.RankMixed.MixedArc
