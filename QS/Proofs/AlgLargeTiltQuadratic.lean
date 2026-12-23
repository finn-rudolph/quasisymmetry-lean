module

public import QS.Proofs.AlgLargeTiltModes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Quadratic comparison. The pressure variable can have rate ten,
so the component at ten is used only after excluding its nonzero branch. -/

@[expose] public section

namespace QS.LargeTilt

open Polynomial

noncomputable section

def spectrumQ (h u v j r : ℂ) : ℂ[X] :=
  C (24000*(5*u^2-v^2))*X^4+C (14400*j*v)*X^6+
  C (80*(20*j^2+149*u^2+5*v^2))*X^8+C (33600*r*v)*X^9-
  C (6000*j*v)*X^10+C (32000*j*r)*X^11+
  C (40*(40*h*u^2+40*h*v^2-21*u^2))*X^12-C (12000*r*v)*X^13+C (44800*r^2)*X^14

def spectrumL (u v j r : ℂ) : ℂ[X] :=
  C (2000*(5*u^2-v^2))*X^4+C (2000*j*v)*X^6+C (100*(19*u^2-v^2))*X^8+
  C (2000*r*v)*X^9+C (100*j*v)*X^10+C (30*u^2)*X^12+C (100*r*v)*X^13

-- Expand the quadratic forms on the four simultaneous eigenspaces.
set_option maxHeartbeats 600000 in
theorem spectra (h u v j r : ℂ) :
    100*quad h (product2 (modes u v j r) (modes u v j r)) = spectrumQ h u v j r ∧
    100*drift (product2 (modes u v j r) (modes u v j r)) = spectrumL u v j r := by
  obtain ⟨a,rfl⟩ : ∃ a : ℂ, u = 10*a := ⟨u/10,by ring⟩
  obtain ⟨b,rfl⟩ : ∃ b : ℂ, r = 2*b := ⟨r/2,by ring⟩
  simp only [quad,drift,product2,modes,spectrumQ,spectrumL,
    show 3*(10*a)/10 = 3*a by ring,show 5*(2*b)/2 = 5*b by ring,
    Algebra.smul_def,Polynomial.algebraMap_eq,map_mul,map_add,map_sub,map_ofNat,map_pow]
  constructor <;> ring

variable {A : Type} [CommRing A] [Algebra ℂ A]
  {p : Frame A} {E : Derivation ℂ A A} {h : ℂ} {w : A} {χ : A →ₐ[ℂ] ℂ}
  {f : Flat p E h w}

namespace Point

variable (q : Point f χ)

theorem quad_wave : q.toProbe.Waves 2 (100*quad h (product2 p.val p.val))
    (spectrumQ h q.u q.v q.j q.r) := by
  have rel : Rel (q.toProbe.Waves 2) := by
    refine ⟨Probe.Waves.add,Probe.Waves.sub,?_⟩
    intro c x y hx
    rw [Algebra.smul_def,Algebra.smul_def,Polynomial.algebraMap_eq]
    exact hx.scalar c
  rw [← (spectra h q.u q.v q.j q.r).1]
  exact (rel.quad_map h (fun i j => (q.waves i).mul (q.waves j))).num 100

theorem drift_wave : q.toProbe.Waves 2 (100*drift (product2 p.val p.val))
    (spectrumL q.u q.v q.j q.r) := by
  have rel : Rel (q.toProbe.Waves 2) := by
    refine ⟨Probe.Waves.add,Probe.Waves.sub,?_⟩
    intro c x y hx
    rw [Algebra.smul_def,Algebra.smul_def,Polynomial.algebraMap_eq]
    exact hx.scalar c
  rw [← (spectra h q.u q.v q.j q.r).2]
  exact (rel.drift_map (fun i j => (q.waves i).mul (q.waves j))).num 100

theorem compare (m : ℕ) (e : m ≠ 10 ∨ w = 0) :
    ((m:ℂ)-1)*(spectrumQ h q.u q.v q.j q.r).coeff m -
      36*(spectrumL q.u q.v q.j q.r).coeff m = 0 := by
  have wo : q.toProbe.read 2 m w 0 := by
    rcases e with hn|rfl
    · have u : Tone E (q.q 2) w 10 (q.q 2 w) := by
        apply Tone.of_rate rfl
        rw [Algebra.smul_def,map_ofNat]
        exact q.higher f.w3
      exact u.vanish (by exact_mod_cast hn)
    exact Observe.zero
  have z : ∀ x, p.error w x → q.toProbe.read 2 m x 0 := by
    intro x hx
    simpa using (q.quiet (p.off_rest w hx.1)).observe m
  have c : q.toProbe.Waves 2 (cube (product3 p.val)) 0 := .high (p.c3 w)
  have a : q.toProbe.Waves 2 (fourth (product4 p.val)) 0 :=
    .high (Ideal.pow_le_pow_right (by decide : 2+1 ≤ 4) (p.f2 w))
  have hi {x : A} {b : ℂ} (e : q.toProbe.read 2 m (100*x) b) :
      q.toProbe.read 2 m x (b/100) := by
    have e' := Observe.scalar e (1/100)
    have inv : algebraMap ℂ A (1/100)*100 = 1 := by
      rw [← map_ofNat (algebraMap ℂ A) 100,← map_mul]; norm_num
    rwa [← mul_assoc,inv,one_mul,one_div,mul_comm,← div_eq_mul_inv] at e'
  have r := f.projected z wo (hi (q.quad_wave.observe m)) (c.observe m)
    (by simpa using a.observe m) (hi (q.drift_wave.observe m))
  rw [coeff_zero,add_zero] at r
  linear_combination 100*r

theorem seven : q.r = 0 := by
  have e := q.compare 14 (.inl (by decide))
  simp only [spectrumQ,spectrumL,coeff_add,coeff_sub,coeff_C_mul_X_pow] at e
  norm_num at e
  exact e

theorem twelve : 220*h*(q.u^2+q.v^2) = 129*q.u^2 := by
  have e := q.compare 12 (.inl (by decide))
  simp only [spectrumQ,spectrumL,coeff_add,coeff_sub,coeff_C_mul_X_pow] at e
  norm_num at e
  linear_combination e / 80

theorem eight : 35*q.j^2+47*q.u^2+20*q.v^2 = 0 := by
  have e := q.compare 8 (.inl (by decide))
  simp only [spectrumQ,spectrumL,coeff_add,coeff_sub,coeff_C_mul_X_pow] at e
  norm_num at e
  linear_combination e / 320

theorem ten (hw : w = 0) : q.j*q.v = 0 := by
  have e := q.compare 10 (.inr hw)
  simp only [spectrumQ,spectrumL,coeff_add,coeff_sub,coeff_C_mul_X_pow] at e
  norm_num at e
  linear_combination -e / 57600

end Point
end
end QS.LargeTilt
