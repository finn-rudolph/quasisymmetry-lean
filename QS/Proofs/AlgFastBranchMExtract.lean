module

public import QS.Proofs.AlgFastBranchMSign
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The remaining term with a pole in ℓ is regular by the third row.
We keep its factor σ implicit. All arguments work when σ=0 as well. -/

@[expose] public section

namespace QS.ParticularAlg.Fast.Branch

open PressurePlace Symbols MTest

noncomputable section

namespace Polar

variable (w : Polar)

def coeffW (d : ℕ → ℂ) := Form.value (w.input d) sigma

def W (d : ℕ → ℂ) := w.coeffW d*w.x^3*w.c*w.Y*w.k^2

theorem coeff_const (d : ℕ → ℂ) :
    w.coeffW d = algebraMap ℂ Germ (Form.value d sigma) := by
  simp only [coeffW,sigma,Form.value,Form.scale,input,Tilt.initial,Tilt.input,
    map_mul,map_add,map_sub,map_intCast]

theorem W_head (d : ℕ → ℂ) :
    w.Y*w.c^4*Form.value (w.input d) MTest.head =
    w.Y*(w.c^4*Form.value (w.input d) rem4)+w.W d := by
  change _ * (Form.value (w.input d) rem4+
    (w.k*w.k*(w.X*w.X*w.X))*w.coeffW d) = _
  unfold W x
  ring

theorem mag_ell (hp : w.p ≠ 0) : w.Y*w.k⁻¹^2*w.mag = w.c^2 := by
  rw [mag,mul_right_comm,← show w.coef = w.Y*(1+w.v^2) from rfl,← w.coefficient hp]
  have hn := w.hk.ne_zero
  field_simp

private theorem collect_bands {c y l a b s t u : Germ} (hu : u ≠ 0) (hy : y*l*u = c^2)
    (ha : c^5*a = u*s) (hb : c^6*b = u*t) :
    y*c^4*(l*(a+b)) = c*s+t := by
  apply mul_left_cancel₀ hu
  linear_combination c*ha+hb+c^4*(a+b)*hy

-- Instantiate both checked jet bands and their two packed substitutions.
set_option maxHeartbeats 900000 in
theorem W_bands (hp : w.p ≠ 0) (d : ℕ → ℂ) :
    w.Y*w.c^4*(w.k⁻¹^2*(Cert.eval (w.input d) (band 5)+Cert.eval (w.input d) (band 6))) =
    w.c*Formula.val (w.params d) fifth+Formula.val (w.params d) sixth := by
  have hv : w.mag ≠ 0 := by
    have hh := w.rq hp
    intro h
    change 1+w.v^2 = 0 at h
    rw [h,mul_zero,mul_zero] at hh
    exact zero_ne_one hh
  have h₅ : w.c^5*Cert.eval (w.input d) (band 5) = w.mag*Formula.val (w.params d) fifth :=
    MTest.check (n := 5) (q := fifth) five_ok hom5 supp5 (w.input d) (w.params d) w.c (w.params_eval hp d)
  have h₆ : w.c^6*Cert.eval (w.input d) (band 6) = w.mag*Formula.val (w.params d) sixth :=
    MTest.check (n := 6) (q := sixth) six_ok hom6 supp6 (w.input d) (w.params d) w.c (w.params_eval hp d)
  exact collect_bands hv (w.mag_ell hp) h₅ h₆

end Polar

namespace Signed.Regular

variable {w : Polar} {u : Signed w} (f : u.Regular)

include f in
theorem fifth_mem (d : ℕ → ℂ) :
    Formula.val (w.params d) fifth ∈ u.horizon := by
  have hf : w.H ∈ u.horizon := by rw [← f.H_val]; exact f.H.property
  have hn : w.N ∈ u.horizon := add_mem u.hS (mul_mem (mul_mem (ofNat_mem _ 2)
    u.a₀.property) u.hB)
  let args : ℕ → u.horizon
    | 1 => ⟨w.k⁻¹*w.k⁻¹,by rw [← pow_two]; exact u.ℓ.property⟩
    | 2 => ⟨w.n,f.n⟩
    | 4 => u.x₀
    | 5 => u.a₀
    | 6 => ⟨w.B,u.hB⟩
    | 7 => ⟨w.H,hf⟩
    | 8 => ⟨w.N,hn⟩
    | 12 => ⟨w.v,u.hv⟩
    | i => algebraMap ℂ _ (d i)
  exact (Formula.val args (fiveExpr (Formula.x 1))).property

include f in
theorem low_mem (d : ℕ → ℂ) {n : ℕ} {p : Cert.CPoly} (h : MTest.ok n p = true) :
    w.c^n*Cert.eval (w.input d) p ∈ u.horizon := by
  rw [MTest.ok,Bool.and_eq_true] at h
  exact LowRow.regular (c := w.c) u.c₀.property h.1 h.2 (Signed.m_low f d)

theorem W_eq (d : ℕ → ℂ) (h : Cert.eval (w.input d) Rows.Mrow = 0) :
    ∃ i j k : u.horizon, w.W d =
      (-f.remainder + u.c₀*i+u.ℓ*j+u.x₀*u.y₀*k).val := by
  let t := w.c^3*(Cert.eval (w.input d) MTest.tail+Cert.eval (w.input d) both)
  let e := w.c^4*Cert.eval (w.input d) MTest.inv
  let x := w.c^3*Cert.eval (w.input d) MTest.tilt
  have ht : t ∈ u.horizon := by
    unfold t
    rw [mul_add]
    exact add_mem (f.low_mem d tail_ok) (f.low_mem d both_ok)
  have he : e ∈ u.horizon := f.low_mem d inv_ok
  have hx : x ∈ u.horizon := f.low_mem d tilt_ok
  let V := Formula.val (w.params d) fifth
  refine ⟨⟨-(V+w.Y*t),neg_mem (add_mem (f.fifth_mem d) (mul_mem u.y₀.property ht))⟩,
    ⟨-(w.Y*e),neg_mem (mul_mem u.y₀.property he)⟩,⟨-x,neg_mem hx⟩,?_⟩
  change w.W d = -((six u.x₀ u.t₀ u.a₀ u.b₀ f.H (N u) f.R f.O).val +
      w.Y*(four u.t₀ u.a₀ u.b₀ u.y₀ f.H).val) + w.c * -(V+w.Y*t)+w.ell * -(w.Y*e)+w.x*w.Y*(-x)
  rw [f.six_val d,← f.four_val d]
  have eq := MTest.split h
  change _ + w.k⁻¹^2*_ + w.k⁻¹^2*_ + w.X*_ + _ = 0 at eq
  have hi : w.k⁻¹^2*Cert.eval (w.input d) invRaw =
      w.k⁻¹^2*Cert.eval (w.input d) MTest.inv+Cert.eval (w.input d) both := by
    rw [inv_eq,mul_add,← mul_assoc _ ((w.input d 0)^2),← mul_pow]
    change _ + (w.k⁻¹*w.k)^2*_ = _
    rw [inv_mul_cancel₀ w.hk.ne_zero,one_pow,one_mul]
  rw [hi] at eq
  have hX : w.x - w.c*w.X = 0 := by unfold Polar.x; ring
  dsimp only [t,e,x,V,Polar.ell]
  linear_combination w.Y*w.c^4*eq - w.W_head d - w.W_bands u.hp d +
    w.Y*w.c^3*Cert.eval (w.input d) MTest.tilt*hX

end Signed.Regular

end

end QS.ParticularAlg.Fast.Branch
