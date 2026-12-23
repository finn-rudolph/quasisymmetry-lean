module

public import QS.Proofs.PlaceTiltLiftChart
import Mathlib.Tactic.Linarith

/-! Advancing by a power of z = 1/k without assuming unramifiedness.
The indicial calculation is used only if one of the three errors
strictly dominates the proposed next power. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.Line

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f : F} {h : Curve F k} {e : ℕ → ℂ}
  {A Z : ℂ} {b c t : Triple ℂ}

def base (u w : F) (a b c : ℂ) : F :=
  algebraMap ℂ F a + algebraMap ℂ F b*u + algebraMap ℂ F c*w

theorem read {a b c d : ℂ} (nf : f ≠ 0) :
    HasLimit v ((x - base u w a b c) / f) d ↔ Rep v u w f x ⟨a,b,c,d⟩ := by
  rw [err nf,sub_sub]
  rfl

def Free (h : Curve F k) (v : Valuation F ℤᵐ⁰) (x p Y : F) (e : ℕ → ℂ) (A Z : ℂ) :=
  ∀ {u w f : F} {b c t : Triple ℂ} {r : ℚ}, 0 < r → r < 3 →
    Chart h v x p Y e u w f A Z b c t r 0 0 0 → t.X = 0 ∧ t.V = 0 ∧ t.U = 0

theorem advance (l : Base h v x p Y e A Z) (hl : Free h v x p Y e A Z)
    {m : ℕ} (hm : m ≤ 2)
    (hu : u = if m = 0 then 0 else k⁻¹) (hw : w = if m = 2 then k⁻¹^2 else 0)
    (hx : v (k⁻¹*x - base u w A b.X c.X) < v (k⁻¹^m))
    (hv : v (k⁻¹*(p-x) - base u w A b.V c.V) < v (k⁻¹^m))
    (ht : v (k⁻¹*Y - base u w Z b.U c.U) < v (k⁻¹^m)) :
    ∃ t, Chart h v x p Y e u w (k⁻¹^(m+1)) A Z b c t (m+1)
      (if m = 0 then 1 else 0) (if m = 1 then 1 else 0) (if m = 2 then 1 else 0) := by
  obtain ⟨f,r,d,X,V,U,hs,ha,hb,hc,hd⟩ := LiftJet.choose h l.place l.nz l.sz hx hv ht
  have H : Chart h v x p Y e u w f A Z b c ⟨X,V,U⟩ r
      (if m = 0 then d else 0) (if m = 1 then d else 0) (if m = 2 then d else 0) := by
    refine ⟨l,?_,?_,?_,(read hs.nf).mp ha,(read hs.nf).mp hb,(read hs.nf).mp hc⟩
    · rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
        simp only [hu,hw,show (1:ℕ) ≠ 0 by decide,show (2:ℕ) ≠ 0 by decide,
          show (2:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 1 by decide,show (0:ℕ) ≠ 2 by decide,
          show (1:ℕ) ≠ 2 by decide,↓reduceIte]
      · exact hs.one h
      · exact hs.two h
      · exact hs.three h
    · apply lt_of_lt_of_le _ hs.zs
      rw [← ord_lt (pow_ne_zero _ l.nz) (pow_ne_zero _ l.nz), (ord_isOrder v).pow l.nz,
        (ord_isOrder v).pow l.nz]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast (show m+1 < 4 by omega)) ((ord_pos l.nz).mpr l.sz)
    · by_cases hm' : m = 0
      · subst m
        simpa [Rep,vec,hu] using (err hs.nf).mp hs.limit
      · simpa [Rep,vec,hu,hm'] using hs.fp
  rcases hd with ⟨rfl,rfl,rfl⟩ | ⟨rfl,h1,h2,h3⟩
  · refine ⟨⟨X,V,U⟩,?_⟩
    push_cast at H
    exact H
  simp only [ite_self] at H
  have hm' : (m:ℚ) ≤ 2 := by exact_mod_cast hm
  exact (h3 (hl (lt_of_le_of_lt (by positivity) h1) (by linarith) H)).elim

theorem levelOne (l : Base h v x p Y e A Z) (hl : Free h v x p Y e A Z) :
    ∃ t, Chart h v x p Y e 0 0 k⁻¹ A Z nil nil t 1 1 0 0 := by
  have H := advance (m := 0) (b := nil) (c := nil) l hl (by decide)
    (u := 0) (w := 0) rfl rfl
    (by simpa [base,HasLimit] using l.tilt)
    (by simpa [base,HasLimit] using l.speed)
    (by simpa [base,HasLimit] using l.spin)
  simpa using H

theorem levelTwo (l : Chart h v x p Y e 0 0 k⁻¹ A Z nil nil b 1 1 0 0)
    (hl : Free h v x p Y e A Z) :
    ∃ t, Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) A Z b nil t 2 0 1 0 := by
  have H := advance (m := 1) (b := b) (c := nil) l.src hl (by decide)
    (u := k⁻¹) (w := 0) rfl rfl
    (by simpa [base,Rep,vec] using l.tilt)
    (by simpa [base,Rep,vec] using l.speed)
    (by simpa [base,Rep,vec] using l.spin)
  norm_num at H ⊢
  exact H

theorem levelThree (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) A Z b nil c 2 0 1 0)
    (hl : Free h v x p Y e A Z) :
    ∃ t, Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) A Z b c t 3 0 0 1 := by
  have H := advance (m := 2) (b := b) (c := c) l.src hl (by decide)
    (u := k⁻¹) (w := k⁻¹^2) rfl rfl
    (by simpa [base,Rep,vec] using l.tilt)
    (by simpa [base,Rep,vec] using l.speed)
    (by simpa [base,Rep,vec] using l.spin)
  norm_num at H ⊢
  exact H

end
end QS.PressurePlace.LiftJet.Line
