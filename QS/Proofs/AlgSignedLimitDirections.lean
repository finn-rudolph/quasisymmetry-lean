module

public import QS.Proofs.AlgSignedLimitChoose
public import QS.Proofs.AlgSignedLimitSystem
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! First coefficients at the nonzero finite direction.
Our names h₁,j₁,w₁ refer to the corrections to h, j and w. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

variable {R : Type} [Field R] [Algebra ℂ R] {K ε b w G : R} {o : R → ℚ}
  {E : Derivation ℂ R R} {x g L X Y Z : ℂ} {p : Clock K E o} {s : Scale p ε L}

def h₁ (g L Y : ℂ) := L*Y/g
def j₁ (g L Y : ℂ) := (L+4)*h₁ g L Y
def w₁ (x L X : ℂ) := X-(1-x)*(L*X/x)
def r₀ (x : ℂ) := 2-3*x
def r₁ (x g L X Y : ℂ) := (1-x)*h₁ g L Y-2*X-w₁ x L X
def p₂ (x L X : ℂ) := ((1-x)*L+4*x)*w₁ x L X
def p₃ (x L X : ℂ) := ((1-x)*L+3*x)*p₂ x L X+6*x^2*w₁ x L X
def s₂ (x g L X Y : ℂ) :=
  ((1-x)*L+r₀ x+x)*r₁ x g L X Y+(r₁ x g L X Y+w₁ x L X)*r₀ x
def s₃ (x g L X Y : ℂ) :=
  ((1-x)*L+r₀ x+2*x)*s₂ x g L X Y+(r₁ x g L X Y+2*w₁ x L X)*(r₀ x+x)*r₀ x

theorem var_h (hv : Var s (normed K G) g Y) (hg : g ≠ 0) :
    Var s (radial E G) 2 (h₁ g L Y) := by
  let _ := charZero_of_injective_algebraMap (algebraMap ℂ R).injective
  have hk := p.trans.ne_zero
  have hn : G ≠ 0 := fun h => (hv.base.order hg).1 (by rw [normed,h,zero_div])
  have he : radial E G = 2+E (normed K G)*(normed K G)⁻¹ := by
    unfold radial normed
    simp only [div_eq_mul_inv,pow_two,E.leibniz,E.leibniz_inv,smul_eq_mul,p.euler]
    field_simp
    ring
  rw [he]
  simpa only [zero_mul,add_zero,zero_add,h₁,div_eq_mul_inv] using
    (Var.num s 2).add (hv.diff.prod (hv.inv hg))

theorem var_j (hn : G ≠ 0) (hv : Var s (radial E G) 2 (h₁ g L Y)) :
    Var s (accel E G) 4 (j₁ g L Y) := by
  have he : accel E G = E (radial E G)+radial E G^2 := by
    unfold radial accel
    simp only [div_eq_mul_inv,E.leibniz,E.leibniz_inv,smul_eq_mul]
    field_simp
    ring
  rw [he]
  unfold j₁
  convert hv.diff.add hv.sq using 1 <;> ring

theorem var_w (hx : x ≠ 0) (hb : Var s b x X) (hd : (1-b)*E b=b*(b-w)) :
    Var s w x (w₁ x L X) := by
  have hn := (hb.base.order hx).1
  have he : w=b-(1-b)*(E b*b⁻¹) := by
    field_simp
    linear_combination hd
  rw [he]
  simpa only [w₁,zero_mul,mul_zero,zero_add,add_zero,sub_zero,div_eq_mul_inv] using
    hb.sub (((Var.one s).sub hb).prod (hb.diff.prod (hb.inv hx)))

theorem var_z {c : ℂ} (hz : Var s (direction K c) 0 Z) : Z=0 ∨ L = -2 := by
  have hk := p.trans.ne_zero
  have he : E (direction K c) = -(2*direction K c) := by
    simp only [direction,div_eq_mul_inv,pow_two,E.leibniz,E.leibniz_inv,
      p.euler,E.map_algebraMap,smul_eq_mul]
    field_simp
    ring
  have hh := hz.diff.equal ((Var.num s 2).prod hz).neg he (by ring)
  have ht : Z*(L+2) = 0 := by linear_combination hh
  exact (mul_eq_zero.mp ht).imp_right eq_neg_of_add_eq_zero_left


end

end QS.ParticularAlg.ConicEnd
