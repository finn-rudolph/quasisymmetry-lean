module

public import QS.Lib.ParticularPlaceSpin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The double-root argument at a spin pole. Work in a variable y with
K = w + V y + a y² and A = y Z. The constant and linear terms
in K(f−K)−1 vanish by evaluating twice over y = 0. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Spin

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k y Z K : F} {h : Curve F k} {a V w d : ℂ}

def quadTail {L : Type*} [Field L] (a V w d y : L) :=
  V*(1-V)+a*(d-2*w)+a*(1-2*V)*y-a^2*y^2

theorem double_zero (hv : IsPlace v) (hy : v y < 1) (ny : y ≠ 0) (hz : v Z ≤ 1)
    {c₀ c₁ : ℂ} (he : algebraMap ℂ F c₀ + algebraMap ℂ F c₁*y = y^2*Z) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hh := ((limit_const v c₀).add ((limit_const v c₁).mul (limit_zero.mpr hy) hv))
  rw [he,mul_zero,add_zero] at hh
  have h₀ : c₀ = 0 := hh.unique (limit_zero.mpr (by rw [mul_comm]; exact mul_small hz (sq_zero hy))) hv
  rw [h₀,map_zero,zero_add,sq,mul_assoc,mul_comm (algebraMap ℂ F c₁)] at he
  have ht := mul_left_cancel₀ ny he
  have h₁ := limit_const v c₁
  rw [ht] at h₁
  exact ⟨h₀,h₁.unique (limit_zero.mpr (by rw [mul_comm]; exact mul_small hz hy)) hv⟩

theorem double_root (h : Curve F k)
    (hy : h.diff y ≠ 0) (hk : k^2 = algebraMap ℂ F w + algebraMap ℂ F V*y +
      algebraMap ℂ F a*y^2)
    (he : (y*Z)^2 = k^2*(y+algebraMap ℂ F d-k^2)-1)
    (hr : ∀ v : Valuation F ℤᵐ⁰, IsPlace v → v k ≤ 1 → v Z ≤ 1) :
    w*(d-w) = 1 ∧ w+V*(d-2*w) = 0 ∧
      Z^2 = quadTail (algebraMap ℂ F a) (algebraMap ℂ F V)
        (algebraMap ℂ F w) (algebraMap ℂ F d) y := by
  have ny : y ≠ 0 := by rintro rfl; exact hy h.diff_zero
  have ht : algebraMap ℂ F (w*(d-w)-1)+algebraMap ℂ F (w+V*(d-2*w))*y =
      y^2*(Z^2-quadTail (algebraMap ℂ F a) (algebraMap ℂ F V) (algebraMap ℂ F w)
        (algebraMap ℂ F d) y) := by
    rw [hk] at he
    simp only [map_mul,map_add,map_sub,map_one,map_ofNat,quadTail]
    linear_combination -he
  obtain ⟨u,hu,h₀⟩ := h.takes hy 0
  have hh := limit_zero.mp h₀
  have hm : u k ≤ 1 := by
    apply reg_of_sq
    rw [hk]
    exact u.map_add_le (u.map_add_le (hu.const_le _) (reg_mul (hu.const_le _) hh.le))
      (reg_mul (hu.const_le _) (sq_zero hh).le)
  have hc := hu.const_le V
  have ha := hu.const_le a
  have h₂ := hu.num 2
  obtain ⟨hs,hv⟩ := double_zero hu hh ny
    (u.map_sub_le (reg_pow (hr u hu hm) 2)
      (u.map_sub_le (u.map_add_le (u.map_add_le
        (reg_mul hc (u.map_sub_le (by simp) hc))
        (reg_mul ha (u.map_sub_le (hu.const_le d) (reg_mul h₂ (hu.const_le w)))))
        (reg_mul (reg_mul ha (u.map_sub_le (by simp) (reg_mul h₂ hc))) hh.le))
        (reg_mul (reg_pow ha 2) (sq_zero hh).le))) ht
  rw [hs,hv,map_zero,zero_mul,add_zero] at ht
  exact ⟨sub_eq_zero.mp hs,hv,sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left
    (pow_ne_zero 2 ny))⟩

theorem double_consts (ha : a ≠ 0) (hs : w*(d-w) = 1) (hv : w+V*(d-2*w) = 0) :
    let M := a*(d-2*w)
    M ≠ 0 ∧ V ≠ 0 ∧ V ≠ 1 ∧ a*w = -V*M ∧ a^2 = M^2*V*(V-1) := by
  intro M
  have hw := left_ne_zero_of_mul_eq_one hs
  have he : a*w = -V*M := by unfold M; linear_combination a*hv
  have h₂ : a^2 = M^2*V*(V-1) := by
    unfold M
    linear_combination -a^2*hs - a^2*(V*(d-2*w)-w-(d-2*w))*hv
  have hn := mul_ne_zero ha hw
  rw [he] at hn
  refine ⟨(mul_ne_zero_iff.mp hn).2,?_,?_,he,h₂⟩
  · intro hm; exact hn (by rw [hm]; ring)
  intro hm
  exact (pow_ne_zero 2 ha) (by rw [h₂,hm]; ring)

end
end QS.PressurePlace.LiftJet.Spin
