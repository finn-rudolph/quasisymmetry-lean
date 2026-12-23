module

public import QS.Proofs.PlaceMixtureBoundData
import Mathlib.Tactic.Ring

/-! No fractional correction intervenes at a half-speed pole.
Use the three triangular indicial equations only at strictly
nonintegral orders. -/

public section

namespace QS.PressurePlace.LiftJet.Line.Taylor.Bounded

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y z f : F} {h : Curve F k} {e : ℕ → ℂ}
  {j t d : ℂ} {s : Series} {m : ℕ} {r : ℚ} {w : Triple ℂ}

theorem frac_err {u : ℕ → ℂ} {X : Seq} (st : Step v z f m r 0)
    (hx : HasLimit v ((x-cut z u X m)/f) d) :
    v (x-(cut z u X (m+1)+algebraMap ℂ F d*f)) < v f := by
  have he := hx.sub ((limit_const v (atC u X (m+1))).mul st.limit st.place)
  rw [mul_zero,sub_zero,← mul_div_assoc,← sub_div,sub_sub,← cut] at he
  rw [← sub_sub]
  exact (err st.nf).mp he

theorem between (hm : (m:ℚ) < r) (hr : r < m+1) (i : ℕ) : (r:ℂ)-i ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hh : r = (i:ℚ) := by exact_mod_cast he
  rw [hh] at hm hr
  have hu : m < i := by exact_mod_cast hm
  have hv : i < m+1 := by exact_mod_cast hr
  omega

theorem Source.no_frac (l : Source h v x p Y e j t)
    (hs : s 0 = init e j t) (st : Step v k⁻¹ f m r 0)
    (hm : (m:ℚ) < r) (hr : r < m+1)
    (hw : Change v k x p Y e s m f w) : w.X = 0 ∧ w.V = 0 ∧ w.U = 0 := by
  have hx := frac_err st hw.X
  have hv := frac_err st hw.V
  have hu := frac_err st hw.U
  let a := point e j t r w
  have chk {p : Formula} (hh : Rule.check mods p = true) :=
    Rule.check_ok hh a l.inv (by simp [Rule.Good,mods,a,point,l.hj]; norm_num)
  have hj : j ≠ 0 := by intro hh; have := l.hj; rw [hh] at this; norm_num at this
  have nn := l.motion.nn
  have h₀ : (r:ℂ) ≠ 0 := by simpa using between hm hr 0
  have hX : w.X = 0 := by
    have H := (fit l (w := w) (L := triX) hs st hx hv hu rfl rfl rfl rfl).riccati
    rw [zero_mul,zero_add] at H
    have h₁ := chk r_ok
    rw [val_subF,val_sc,H,mul_zero,zero_sub,neg_eq_zero] at h₁
    have hh : (r:ℂ)-4 ≠ 0 := by simpa using between hm hr 4
    simpa [diag,val_subF,val,a,point,hj,nn,hh] using h₁
  have hV : w.V = 0 := by
    have H := (fit l (w := w) (L := triV) hs st hx hv hu rfl
      (by simp [triV,sym,val,hX]) rfl rfl).vanish q_bound l.q
    rw [zero_mul,zero_add] at H
    have h₁ := chk q_ok
    rw [val_subF,val_sc,H,mul_zero,zero_sub,neg_eq_zero] at h₁
    have hh : (r:ℂ)-6 ≠ 0 := by simpa using between hm hr 6
    simpa [diag,val_subF,val,a,point,hj,nn,hh] using h₁
  refine ⟨hX,hV,?_⟩
  have H := (fit l (w := w) (L := triU) hs st hx hv hu rfl
    (by simp [triU,sym,val,hX]) (by simp [triU,sym,val,hV]) rfl).vanish c_bound l.c
  rw [zero_mul,zero_add] at H
  have h₁ := chk c_ok
  rw [val_subF,val_sc,H,mul_zero,zero_sub,neg_eq_zero] at h₁
  simpa [val_sc,lastDiag,val_sqF,val,a,point,h₀,nn] using h₁

theorem Source.next (l : Source h v x p Y e j t) (hl : Close v k x p Y e j t s m) :
    ∃ w, Change v k x p Y e s m (k⁻¹^(m+1)) w := by
  have nz := inv_ne_zero l.motion.nk
  obtain ⟨f,r,d,A,B,U,st,hx,hv,hu,H⟩ := choose h l.place nz
    (limit_zero.mp (limit_inv_pole l.pole)) hl.X hl.V hl.U
  have hw : Change v k x p Y e s m f ⟨A,B,U⟩ := ⟨hx,hv,hu⟩
  rcases H with ⟨_,rfl,_⟩|⟨rfl,hm,hr,hz⟩
  · exact ⟨_,hw⟩
  exact (hz (l.no_frac hl.head st hm hr hw)).elim

end QS.PressurePlace.LiftJet.Line.Taylor.Bounded
