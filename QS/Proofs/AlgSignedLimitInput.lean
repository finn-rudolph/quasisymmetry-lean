module

public import QS.Proofs.AlgSignedLimitSystem
public import QS.Proofs.AlgSignedLimitReverse
import QS.Lib.ActiveClockFieldActivity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! The real centre and the branch where the radial denominator
vanishes identically. -/

@[expose] public section

namespace QS.ParticularAlg.ConicEnd

open EndPoint

noncomputable section

open LaurentSeries Pressure Speed Signed Tilt

theorem positive {d : PressureData} {J : Set ℝ} {s : ℝ} (h : Chart d J s)
    (hk : taylorAt d.k s ≠ 0) :
    Positive (normed (taylorAt d.k s) (norm (taylorAt d.pD s) (taylorAt d.Yc s))) := by
  intro c he
  rw [normed,Tilt.norm,←taylor_Gc h.regular h.center,
    div_eq_iff (pow_ne_zero _ hk),LaurentSeries.algebraMap_apply,
    ← taylor_pow (h.regular.curvature.contDiffAt (h.regular.isOpen.mem_nhds h.center))] at he
  have he' := congrArg (fun y : Germ => y.coeff 0) he
  change (taylorAt d.Gc s).coeff 0 = (HahnSeries.single (0:ℤ) c * taylorAt (fun l => d.k l ^ 2) s).coeff 0 at he'
  rw [HahnSeries.coeff_single_mul,sub_zero,ActiveClock.taylor_coeff_zero,ActiveClock.taylor_coeff_zero] at he'
  have h₀ := congrArg Complex.re he'
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero] at h₀
  have hp := h.positive _ h.center
  rw [h₀] at hp
  have h₁ := congrArg Complex.im he'
  simp only [Complex.ofReal_re,Complex.mul_im,Complex.ofReal_im,mul_zero,zero_add] at h₁
  have hn : d.k s ^ 2 ≠ 0 := fun hz => by rw [hz,mul_zero] at hp;exact lt_irrefl _ hp
  exact ⟨pos_of_mul_pos_left hp (sq_nonneg _),(mul_eq_zero.mp h₁.symm).resolve_right hn⟩

variable {k n x p T : Germ} {c : ℕ → ℂ}

def Branch (c : ℕ → ℂ) (k n x p T : Germ) :=
  Prescribed k n x p T (param c 35) (param c 26) (param c 37) (Tilt.profile c) (fprof c)

theorem split_A (w : Branch c k n x p T) :
    (∃ V w, End (relative (x-p)) k (norm p T*k⁻¹^2) w V) ∨
    ∃ U H, Data k n x p T (param c 35) (param c 26) (param c 37) (Tilt.profile c)
      (fprof c) U H := by
  unfold Branch at w
  obtain ⟨U,H,hu,hh,hr,_⟩ := w.system
  by_cases ha : 4*U+2*k^2 = 0
  · left
    rw [←neg_sub p x]
    exact reverse w.hk w.hs (by rw [relative_apply,w.Dk,mul_div_cancel_right₀ _ w.hs])
      (by rw [relative_apply,hr.DG,mul_div_cancel_left₀ _ w.hs,ha])
  have hm (i : ℕ) : Fixed (param c i) := Fixed.scalar _
  have hn : Fixed (-1) := by simp [Fixed]
  have hn₂ : Fixed 2 := by simpa only [map_ofNat] using Fixed.scalar 2
  have hn₄ : Fixed 4 := by simpa only [map_ofNat] using Fixed.scalar 4
  right
  refine ⟨U,H,w,hr.DG,hr.DU,hm _,hm _,hm _,Tilt.profile_deriv _ _,?_,hu,hh,ha⟩
  exact ((hn.add (hn₂.mul (hm 25))).sub
    (hn₄.mul (hm 27))).sub (hm 37)


end

end QS.ParticularAlg.ConicEnd
