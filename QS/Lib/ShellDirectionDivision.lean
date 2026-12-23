module

public import QS.Lib.ShellDirectionGrade
public import QS.Lib.ShellDirectionParam
import QS.Lib.ShellDirectionFlow
import QS.Lib.ShellDirectionPoints

/-! Division on the vanishing subspace in just one weight. This
uses neither a Hilbert polynomial nor a Jacobian criterion. -/

@[expose] public section

namespace QS.IndependentClock.Shell.Direction

noncomputable section

open MvPolynomial

variable {p f g : Poly}

theorem Vanishes.mul (h : Vanishes f) (g : Poly) : Vanishes (g*f) := by
  constructor
  · intro j hj
    rw [map_mul,h.V j hj,mul_zero]
  · unfold onA
    rw [map_mul,h.A,mul_zero]
  intro j hj
  rw [map_mul,h.I j hj,mul_zero]

private theorem cancel_at (z : Fin 6 → Polynomial ℂ) (t : ℂ)
    (hf : aeval z (f * H) = 0) (hn : Polynomial.eval t (aeval z H) ≠ 0) :
    aeval z f = 0 := by
  rw [map_mul] at hf
  exact (mul_eq_zero.mp hf).resolve_right (fun he => hn (by rw [he,Polynomial.eval_zero]))

theorem Vanishes.cancel (h : Vanishes (f*H)) : Vanishes f := by
  constructor
  · intro j hj
    exact cancel_at _ 1 (h.V j hj) (by simp [H,vertical,tuple])
  · exact cancel_at _ 0 h.A (by simp [H,angle,tuple])
  intro j hj
  exact cancel_at _ 0 (h.I j hj) (by simp [H,iso,tuple])

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Evaluate after using any polynomial combination of the ten jets. -/
theorem mod_jets {q : Fin 10 → Poly} {z : Fin 6 → R}
    (he : p = f + ∑ i, q i * J i) (hj : ∀ i, aeval z (J i) = 0) :
    aeval z p = aeval z f := by
  simp only [he,map_add,map_sum,map_mul,hj,mul_zero,Finset.sum_const_zero,add_zero]

private theorem Vanishes.reduce {q : Fin 10 → Poly}
    (h : Vanishes p) (he : p = f + ∑ i, q i * J i) : Vanishes f := by
  constructor
  · intro j hj
    exact (mod_jets he (fun i => (jets_vanish i).V j hj)).symm.trans (h.V j hj)
  · exact (mod_jets he (fun i => (jets_vanish i).A)).symm.trans h.A
  intro j hj
  exact (mod_jets he (fun i => (jets_vanish i).I j hj)).symm.trans (h.I j hj)

/-- A weight-15 equation of the three curves is H times a weight-14
equation of the same curves, modulo the jets. -/
theorem divide (hc₀ : CutSpans) (hp : Hom p 15) (hv : Vanishes p) :
    ∃ k, Hom k 14 ∧ Vanishes k ∧ ∃ r : Fin 10 → Poly, p = k * H + ∑ i, r i * J i := by
  obtain ⟨c,g,q,he⟩ := lift hc₀ hp
  have h₁ := sub_eq_iff_eq_add'.mp he
  rw [← add_assoc] at h₁
  have hc := independent (hv.reduce h₁)
  rw [hc,sub_zero] at he
  obtain ⟨k,hk,r,hr⟩ := component hp he
  exact ⟨k,hk,(hv.reduce hr).cancel,r,hr⟩

end
end QS.IndependentClock.Shell.Direction
