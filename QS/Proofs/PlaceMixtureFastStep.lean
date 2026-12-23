module

public import QS.Proofs.PlaceMixtureFastRows
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Raise the spin by one more order at a fast pole. The other two columns are available already
from the third-order expansion in `PlaceSpinLiftFast`. -/

@[expose] public section

namespace QS.PressurePlace.LiftJet.I.Fourth

open Formula Cert Face Rows
open scoped LaurentSeries WithZero

noncomputable section

variable {F : IntermediateField ℂ ℂ⸨X⸩} {v : Valuation F ℤᵐ⁰}
  {k x p Y f z g : F} {h : Curve F k} {e : ℕ → ℂ}
  {y A P t X V U H : ℂ} {R : ℚ}

theorem shorten {a b c d : ℂ} (hv : IsPlace v) (hf : v (z^3) < v f)
    (hx : Rep v z (z^2) (z^3) g ⟨a,b,c,d⟩) :
    Variation v z (z^2) f g (Four.scalar a) := by
  refine ⟨b,c,?_⟩
  rw [Rep,vec,← sub_sub] at hx
  have hh := v.map_add_lt (hx.trans hf) (smaller (hv.const_le d) hf)
  rw [sub_add_cancel] at hh
  simpa only [Rep,vec,Four.scalar,map_zero,zero_mul,add_zero] using hh

variable (l : Chart h v x p Y e k⁻¹ (k⁻¹^2) (k⁻¹^3) y A P t 3 X V U 0 0 1)
include l

theorem small_error (st : Step v k⁻¹ f 2 R 0)
    (hr : 2 < R) (hu : R < 3)
    (hh : Rep v k⁻¹ (k⁻¹^2) f Y ⟨t,0,U,H⟩) : H = 0 := by
  have hs : v (k⁻¹^3) < v f := by
    rw [← ord_lt st.nf (pow_ne_zero _ st.nz),(ord_isOrder v).pow st.nz]
    rw [st.ratio,div_lt_iff₀ ((ord_pos st.nz).mpr st.sz)] at hu
    simpa using hu
  have hf := st.three h
  have hz : Variation v k⁻¹ (k⁻¹^2) f k⁻¹ (Four.scalar 0) :=
    ⟨1,0,by simpa [Rep,vec,Four.scalar] using st.fp⟩
  let a := args e y A P t R X V H
  have hp (i : ℕ) (hi : i = 2 ∨ i = 3 ∨ 25 ≤ i) : (I.param i).val a = e i := by
    unfold I.param
    split
    · subst i; simp [val,sqF,sq,a,args,l.localData.slot]
    exact arg_eq i hi
  have L : Low.Model.Fit h x p Y hom a e (Variation v k⁻¹ (k⁻¹^2) f) := by
    refine ⟨l.localData.motion,hf.action (Formula.x 8) rfl hz,
      fun i hi => Variation.of_rep (Spec.short st.sz (l.short.trans hs) i hi),hp,?_,?_,?_⟩
    · simpa [hom,J.atC,J.const,val,Four.scalar] using shorten st.place hs l.tilt
    · simpa [hom,J.atC,J.const,val,Four.scalar,a,args] using shorten st.place hs l.speed
    exact ⟨0,U,hh⟩
  have hc := L.vanish c_bound l.localData.C
  have he := test_ok indicial a l.localData.inv (y_four l.ysq) (by simp)
  rw [val_subF,val_sc,hc,mul_zero,zero_sub,neg_eq_zero,val_sc] at he
  have hh' : (R:ℂ) ≠ 0 := by exact_mod_cast (show R ≠ 0 by linarith)
  have he₂ : (R:ℂ) ≠ 2 := by exact_mod_cast hr.ne'
  have he₃ : (R:ℂ) ≠ 3 := by exact_mod_cast hu.ne
  have hn : factor.val a ≠ 0 := by
    norm_num [factor,val_subF,val,a,args,hh',sub_ne_zero.mpr he₂,sub_ne_zero.mpr he₃]
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by norm_num))).resolve_right hn

theorem extra :
    ∃ H, Rep v k⁻¹ (k⁻¹^2) (k⁻¹^3) Y ⟨t,0,U,H⟩ := by
  have hz := l.localData.nz
  have hs := (read l.frame.nf).mpr l.spin
  have he : HasLimit v ((Y-algebraMap ℂ F t)/k⁻¹^2) U := by
    convert hs using 1
    simp only [base,map_zero,zero_add,zero_mul,add_zero]
    field_simp [l.localData.motion.nk]
    <;> ring
  have hm : v (Y-base k⁻¹ (k⁻¹^2) t 0 U) < v (k⁻¹^2) := by
    simpa only [base,map_zero,zero_mul,add_zero,sub_sub] using (err (pow_ne_zero 2 hz)).mp he
  obtain ⟨f,r,d,a,b,c,st,ha,hb,hc,hd⟩ := LiftJet.choose h l.localData.place hz
    l.localData.sz hm hm hm
  rcases hd with ⟨-,rfl,-⟩|⟨rfl,h₁,h₂,hn⟩
  · exact ⟨a,(read st.nf).mp ha⟩
  norm_num at h₁ h₂
  have hh := small_error l st h₁ h₂ ((read st.nf).mp ha)
  exact (hn ⟨hh,(hb.unique ha st.place).trans hh,(hc.unique ha st.place).trans hh⟩).elim

end
end QS.PressurePlace.LiftJet.I.Fourth
