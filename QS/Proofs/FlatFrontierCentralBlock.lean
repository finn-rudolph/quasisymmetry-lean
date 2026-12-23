module

public import QS.Proofs.FlatFrontierFastJoin
public import QS.Proofs.FlatFrontierDynamics
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

/-! On the join H = 0. The four fast observations split into two pairs at the limit. The
calculation works for any nonzero real direction of (Ld,Lu), including at a zero of Ld itself. -/

@[expose] public section

namespace QS.FrontierOrbit

open Set FlatCollar FrontierStrip FlatFixed

noncomputable section

def J (d : FlatCollar) (x : E3) := (1 + d.frame.η x) * beta d x
def B (d : FlatCollar) (x : E3) := -(d.frame.ρ x ^ 2)⁻¹
def I' (d : FlatCollar) (x : E3) := (d.frame.b x * d.frame.ρ x ^ 2)⁻¹

end

/-- The fast observations are normalized by the length of (Ld,Lu).
The first two rows keep their original normalizations. -/
def Central (d : FlatCollar) (m : ℝ) (p : Plane) (L : Vec → Vec) : Prop :=
  let x := center d m
  let j : ℂ := J d x
  let i : ℂ := I' d x
  let b : ℂ := B d x
  let k : ℂ := beta d x
  let a : ℂ := p.1
  let c : ℂ := p.2
  ∃ D U S : ℂ, ∀ v, L v = ![j*v 4, D*v 1 + U*v 2 + S*v 4 + j*i*v 5,
    c*b*v 0 + a*v 3, c*b*k*v 1 + a*j*v 2, a*j*b*v 0 + c*b*k*v 3,
    a*j*b*k*v 1 + c*b*k*j*v 2]

private theorem pair_zero {a b c d x y : ℂ} (h : a*d-b*c ≠ 0)
    (h₁ : a*x+b*y=0) (h₂ : c*x+d*y=0) : x=0 ∧ y=0 := by
  constructor
  · apply (mul_eq_zero.mp (show (a*d-b*c)*x=0 by linear_combination d*h₁-b*h₂)).resolve_left h
  · apply (mul_eq_zero.mp (show (a*d-b*c)*y=0 by linear_combination a*h₂-c*h₁)).resolve_left h

variable {d : FlatCollar} (hv : d.Valid) (s : Shell d)

include hv s

theorem discriminant {p : Plane} (hp : p ≠ 0) (m : ℝ) :
    p.2^2 * B d (center d m) * beta d (center d m) - p.1^2 * J d (center d m) ≠ 0 := by
  let x := center d m
  have hb : 0 < (d.frame.ρ x ^ 2)⁻¹ :=
    inv_pos.mpr (sq_pos_of_pos (hv.regular.rho_pos (center_reg hv m)))
  have he := eta_pos (d := d) x
  have ha : 0 < p.2 ^ 2 * (d.frame.ρ x ^ 2)⁻¹ + p.1 ^ 2 * (1 + d.frame.η x) := by
    by_cases h : p.1 = 0
    · have h' : p.2 ≠ 0 := fun h₂ => hp (Prod.ext h h₂)
      positivity
    · positivity
  have H := neg_ne_zero.mpr (mul_ne_zero ha.ne' (beta_ne hv s m))
  unfold B J
  dsimp only [x] at H
  convert H using 1
  ring

theorem central_injective {p : Plane} (hp : p ≠ 0) (m : ℝ) {L : Vec → Vec} (hL : Central d m p L)
    {v : Vec} (hz : L v = 0) : v = 0 := by
  let x := center d m
  let a : ℂ := p.1
  let c : ℂ := p.2
  let b : ℂ := B d x
  let j : ℂ := J d x
  let k : ℂ := beta d x
  let i : ℂ := I' d x
  have hx := center_reg hv m
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (beta_ne hv s m)
  have hj : j ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (eta_pos x).ne' (beta_ne hv s m))
  have hb : b ≠ 0 := Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr
    (inv_ne_zero (pow_ne_zero _ (hv.regular.rho_pos hx).ne')))
  have hi : i ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (mul_ne_zero
    (hv.regular.b_pos hx).ne' (pow_ne_zero _ (hv.regular.rho_pos hx).ne')))
  have hd : c^2 * b * k - a^2 * j ≠ 0 := by
    dsimp only [c,b,k,a,j,x]
    exact_mod_cast discriminant hv s hp m
  obtain ⟨D,U,S,he⟩ := hL
  have h := (he v).symm.trans hz
  have he₁ : c*b * (c*b*k) - a * (a*j*b) ≠ 0 := by
    convert mul_ne_zero hb hd using 1
    ring
  have he₂ : c*b*k * (c*b*k*j) - a*j * (a*j*b*k) ≠ 0 := by
    convert mul_ne_zero (mul_ne_zero (mul_ne_zero hb hk) hj) hd using 1
    ring
  obtain ⟨h₀,h₃⟩ := pair_zero (x := v 0) (y := v 3) he₁ (congrFun h 2) (congrFun h 4)
  obtain ⟨h₁,h₂⟩ := pair_zero (x := v 1) (y := v 2) he₂ (congrFun h 3) (congrFun h 5)
  have h₄ : v 4 = 0 := (mul_eq_zero.mp (show j * v 4 = 0 from congrFun h 0)).resolve_left hj
  have h₅ : D*v 1+U*v 2+S*v 4+j*i*v 5=0 := congrFun h 1
  rw [h₁,h₂,h₄,mul_zero,mul_zero,mul_zero,zero_add,zero_add,zero_add] at h₅
  have h₅' := (mul_eq_zero.mp h₅).resolve_left (mul_ne_zero hj hi)
  ext l
  fin_cases l <;> first | exact h₀ | exact h₁ | exact h₂ | exact h₃ | exact h₄ | exact h₅'

end QS.FrontierOrbit
