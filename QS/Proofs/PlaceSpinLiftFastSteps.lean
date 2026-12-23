module

public import QS.Proofs.PlaceSpinLiftFastFit
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Advancing through the possible resonances. The hypotheses on the
errors are strict relative to the preceding power. If one dominates the
next power, the homogeneous pencil gives a contradiction. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I

open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y u w f z : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t r X V U ζ μ ν : ℂ}

def base (u w : F) (a b c : ℂ) : F :=
  algebraMap ℂ F a + algebraMap ℂ F b*u + algebraMap ℂ F c*w

theorem read {a b c d : ℂ} (nf : f ≠ 0) :
    HasLimit v ((x - base u w a b c) / f) d ↔ Rep v u w f x ⟨a,b,c,d⟩ := by
  rw [err nf,sub_sub]
  rfl

theorem advance (l : Local h v x p Y e) (hy : y^2 = -1/4) {m : ℕ} (hm : m ≤ 2)
    (hu : u = if m = 0 then 0 else k⁻¹) (hw : w = if m = 2 then k⁻¹^2 else 0)
    (hx : v (k⁻¹*x - base u w 0 A (x₂ y (e 2))) < v (k⁻¹^m))
    (hv : v (k⁻¹*(p-x) - base u w y 0 P) < v (k⁻¹^m))
    (ht : v (k⁻¹*Y - base u w 0 t 0) < v (k⁻¹^m)) :
    ∃ X V U, Chart h v x p Y e u w (k⁻¹^(m+1)) y A P t (m+1) X V U
      (if m = 0 then 1 else 0) (if m = 1 then 1 else 0) (if m = 2 then 1 else 0) := by
  obtain ⟨f,r,d,X,V,U,hs,ha,hb,hc,hd⟩ := LiftJet.choose h l.place l.nz l.sz hx hv ht
  have H : Chart h v x p Y e u w f y A P t r X V U
      (if m = 0 then d else 0) (if m = 1 then d else 0) (if m = 2 then d else 0) := by
    refine ⟨l,hy,?_,?_,?_,(read hs.nf).mp ha,(read hs.nf).mp hb,(read hs.nf).mp hc⟩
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
  · refine ⟨X,V,U,?_⟩
    push_cast at H
    exact H
  simp only [ite_self] at H
  have hn : r ≠ 1 ∧ r ≠ 2 ∧ r < 3 := by
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl <;>
      norm_num at h1 h2 <;> exact ⟨by linarith, by linarith, by linarith⟩
  exact (h3 (noFraction H hn.1 hn.2.1 hn.2.2)).elim

theorem levelOne (l : Local h v x p Y e) (hy : y^2 = -1/4)
    (hx : v x ≤ 1) (ht : v Y ≤ 1) (hv : HasLimit v (k⁻¹*(p-x)) y) :
    ∃ A V t, Chart h v x p Y e 0 0 k⁻¹ y 0 0 0 1 A V t 1 0 0 := by
  have H := advance (m := 0) (A := 0) (P := 0) (t := 0) l hy (by decide)
    (u := 0) (w := 0) rfl rfl
    (by simpa [base,mul_comm] using mul_small hx l.sz)
    (by simpa [base,HasLimit] using hv)
    (by simpa [base,mul_comm] using mul_small ht l.sz)
  simpa using H

theorem levelTwo (l : Chart h v x p Y e 0 0 k⁻¹ y 0 0 0 1 A 0 t 1 0 0) :
    ∃ X V U, Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) y A 0 t 2 X V U 0 1 0 := by
  have H := advance (m := 1) (A := A) (P := 0) (t := t) l.localData l.ysq (by decide)
    (u := k⁻¹) (w := 0) rfl rfl
    (by simpa [base,Rep,vec] using l.tilt)
    (by simpa [base,Rep,vec] using l.speed)
    (by simpa [base,Rep,vec] using l.spin)
  norm_num at H ⊢; exact H

theorem levelThree (l : Chart h v x p Y e k⁻¹ 0 (k⁻¹^2) y A 0 t 2 (x₂ y (e 2)) P 0 0 1 0) :
    ∃ X V U, Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 X V U 0 0 1 := by
  have H := advance (m := 2) (A := A) (P := P) (t := t) l.localData l.ysq (by decide)
    (u := k⁻¹) (w := k⁻¹^2) rfl rfl
    (by simpa [base,Rep,vec] using l.tilt)
    (by simpa [base,Rep,vec] using l.speed)
    (by simpa [base,Rep,vec] using l.spin)
  norm_num at H ⊢; exact H

end
end QS.PressurePlace.LiftJet.I
